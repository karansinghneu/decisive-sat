"""Paper B computational checks: the 2-core cover bound for perturbed Tseitin formulas.

Standard library only.  Run from the investigation folder (about one to two minutes):
    /usr/bin/env python3 -I experiments/paper_b_checks.py > experiments/results_paper_b_checks.txt

Uses the investigation's validated engine (experiments/perturb/engine.py: CNF, unit propagation,
the reference UP+Gauss propagator `up+gauss`, exact strong-backdoor search).  The reference
propagator detects complete parity classes among the ORIGINAL clauses (grouped by variable set),
runs Gaussian elimination interleaved with unit propagation, and answers SAT only when no
non-parity clause survives.  The proof of the cover bound applies to it verbatim (see the paper,
Remark on engines); the Lean development checks the bound against a conservative model.

Sections:
  [A] validation: pure Tseitin has sb_gauss = 0; implicit-hitting-set and brute-force strong
      backdoor searches agree on every instance in [B];
  [B] the counterexamples quoted in the paper (exact, brute force);
  [C] one nonlinear vertex, AND / MAJ (charge 0 at the perturbed vertex): sb_gauss vs min(d_v-1, c);
  [D] random non-affine vertex functions: sb_gauss <= cov(G, W) with every 2-core vertex
      nonlinear, and sb_gauss <= min(d_v-1, c) with one nonlinear vertex.
Everything here is corroboration on small graphs; the theorems rest on the proofs.
"""
from __future__ import annotations

import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "perturb"))
from engine import (CNF, CONFLICT, OPEN, SAT, Budget, CompiledCNF, Graph,  # noqa: E402
                    Propagator, UnitPropagation, cyclomatic_number, make_propagator,
                    strong_backdoor, strong_backdoor_bruteforce, two_core_vertices)
import graphs as GR  # noqa: E402


# ----------------------------------------------------------------------------- formulas
def edge_list(g: Graph):
    return g.edges                                   # canonical sorted list


def incident(g: Graph, v, edges):
    return [i for i, (a, b) in enumerate(edges) if v in (a, b)]


def build(g: Graph, chi: dict, funcs: dict):
    """Direct (forbid) encoding.  funcs[v] = accepted-pattern predicate on the incident edges of v
    (a function of a tuple of bits, in the order incident(g, v, edges)); vertices absent from
    funcs are linear (parity = chi[v])."""
    edges = edge_list(g)
    clauses = []
    for v in g.nodes:
        inc = incident(g, v, edges)
        acc = funcs.get(v)
        for bits in itertools.product((0, 1), repeat=len(inc)):
            ok = acc(bits) if acc is not None else (sum(bits) & 1) == chi.get(v, 0)
            if not ok:
                clauses.append([i + 1 if b == 0 else -(i + 1) for i, b in zip(inc, bits)])
    return CNF.build(len(edges), clauses, "hybrid")


class ResidualGauss(Propagator):
    """The engine of the paper (Definition of UP+Gauss): UP to a fixpoint; then group the residual
    (surviving, assigned literals removed) clauses by variable set; every complete parity class
    inside a group (all 2^(k-1) clauses forbidding one parity) becomes an XOR row.  CONFLICT if UP
    conflicts or the rows are inconsistent; SAT if the rows are consistent and no other clause
    survives; otherwise OPEN.
    With conservative=True this is the Lean model `Decided`: decided iff UP conflicts, or every
    group EQUALS one complete parity class (then Gaussian elimination answers either way);
    in particular the 'rows inconsistent but another clause survives' CONFLICT is omitted."""

    def __init__(self, cc, conservative=False):
        super().__init__(cc)
        self.up = UnitPropagation(cc)
        self.conservative = conservative
        self.name = "lean-model" if conservative else "residual"

    def closure(self, t, f):
        status, t, f = self.up.closure(t, f)
        if status != OPEN:
            return status, t, f
        assigned = t | f
        groups = {}
        for pm, nm in self.cc.pairs:
            if pm & t or nm & f:
                continue
            fp, fn = pm & ~assigned, nm & ~assigned
            groups.setdefault(fp | fn, set()).add((fp, fn))
        rows, other = [], False
        for vs, members in groups.items():
            k = vs.bit_count()
            by_par = {}
            for fp, fn in members:
                by_par.setdefault(fn.bit_count() & 1, []).append((fp, fn))
            if self.conservative:
                # Lean `IsAllParityClasses`: the group must EQUAL one complete parity class
                if len(by_par) == 1 and len(members) == 1 << (k - 1):
                    rows.append((vs, 1 - next(iter(by_par))))
                else:
                    other = True
                continue
            # reference detector semantics: every complete class inside the group is one XOR row
            for q, cls in by_par.items():
                if len(cls) == 1 << (k - 1):
                    rows.append((vs, 1 - q))       # forbidden patterns have parity q
                else:
                    other = True
        if other and self.conservative:
            return OPEN, t, f
        basis = {}
        for mask, par in rows:
            while mask:
                piv = mask.bit_length() - 1
                if piv in basis:
                    m2, p2 = basis[piv]
                    mask ^= m2
                    par ^= p2
                else:
                    basis[piv] = (mask, par)
                    break
            if not mask and par:
                return CONFLICT, t, f
        return (OPEN if other else SAT), t, f


def propagator(engine, cnf):
    if engine == "reference":
        return make_propagator("up+gauss", cnf)
    cc = CompiledCNF(cnf)
    return ResidualGauss(cc, conservative=(engine == "lean-model"))


ENGINES = ("lean-model", "residual", "reference")


def sb_gauss(cnf, brute=False, engine="reference"):
    prop = propagator(engine, cnf)
    if brute:
        return strong_backdoor_bruteforce(prop, Budget(50_000_000))[0]
    return strong_backdoor(prop, Budget(50_000_000))[0]


def core_edges(g: Graph):
    core = two_core_vertices(g)
    edges = edge_list(g)
    # an edge is in the 2-core iff both endpoints are 2-core vertices AND it survives peeling;
    # for edges between two core vertices this always holds (min degree >= 2 inside the core)
    return [i for i, (a, b) in enumerate(edges) if a in core and b in core], core


def cov(g: Graph, W):
    C, core = core_edges(g)
    edges = edge_list(g)
    inc_core = {v: [i for i in C if v in edges[i]] for v in W}
    for size in range(len(C) + 1):
        for S in itertools.combinations(C, size):
            Ss = set(S)
            if all(len([i for i in inc_core[v] if i not in Ss]) <= 1 for v in W):
                return size
    raise AssertionError


def core_deg(g: Graph, v):
    C, _ = core_edges(g)
    edges = edge_list(g)
    return len([i for i in C if v in edges[i]])


def AND(chi_v):
    return lambda bits: (1 if all(bits) else 0) == chi_v


def MAJ(chi_v):
    return lambda bits: (1 if 2 * sum(bits) > len(bits) else 0) == chi_v


def is_affine(d, accepted):
    for a in range(1 << d):
        for a0 in (0, 1):
            if all(((bin(x & a).count("1") & 1) ^ a0) == (1 if x in accepted else 0)
                   for x in range(1 << d)):
                return True
    return False


def random_nonaffine(d, rng):
    while True:
        acc = frozenset(x for x in range(1 << d) if rng.random() < 0.5)
        if not is_affine(d, acc):
            return lambda bits, acc=acc: sum(b << i for i, b in enumerate(bits)) in acc


# ----------------------------------------------------------------------------- graphs
def g_from(edges):
    g = Graph()
    for u, v in edges:
        g.add_edge(u, v)
    return g


def stranding_graph():
    # v=0, s=1, t=2, x=3, y=4, w=5, z=6: triangles (v,s,t), (t,x,y); tail v-w-z
    return g_from([(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2), (0, 5), (5, 6)])


def theta4():
    # two degree-3 vertices 0 and 1 joined by an edge and by two paths of length 2
    return g_from([(0, 1), (0, 2), (2, 1), (0, 3), (3, 1)])


TEST_GRAPHS = {
    "theta4": theta4(),
    "K4": GR.complete(4),
    "prism3": GR.prism(3),
    "C6": GR.cycle(6),
    "grid3x3": GR.grid(3, 3),
    "wheel5": GR.wheel(5),
    "wheel6": GR.wheel(6),
    "ladder4": GR.ladder(4),
}


# ----------------------------------------------------------------------------- sections
def section_A(out):
    out.append("[A] Validation: pure Tseitin (W empty, odd charge) has sb_gauss = 0 for all three engines")
    for name, g in TEST_GRAPHS.items():
        chi = {g.nodes[0]: 1}
        cnf = build(g, chi, {})
        assert all(sb_gauss(cnf, engine=e) == 0 for e in ENGINES)
    out.append(f"  sb_gauss = 0 on all {len(TEST_GRAPHS)} test graphs {sorted(TEST_GRAPHS)}.")


def section_B(out, rng):
    out.append("\n[B] Counterexamples (exact). sb_gauss by brute-force strong-backdoor search, cross-checked by"
               " the implicit-hitting-set search; engines: " + ", ".join(ENGINES))
    rows = []
    g = stranding_graph()                     # v=0 (core degree 2) and w=5 (tail vertex) are AND
    rows.append(("B1 two triangles sharing t, tail v-w-z; v,w AND; chi = 0", g, [0, 5],
                 build(g, {}, {0: AND(0), 5: AND(0)})))
    g = g_from([(0, 1), (1, 2), (2, 3), (3, 4)])
    rows.append(("B2 path P5; internal vertices AND; chi = 0", g, [1, 2, 3],
                 build(g, {}, {1: AND(0), 2: AND(0), 3: AND(0)})))
    g = GR.cycle(5)
    rows.append(("B3 C5; vertices 0,2 MAJ (= AND at degree 2); chi(4) = 1", g, [0, 2],
                 build(g, {4: 1}, {0: MAJ(0), 2: MAJ(0)})))
    g = theta4()
    f = lambda bits: bits[0] == 1 and (bits[1] ^ bits[2]) == 1      # noqa: E731
    rows.append(("B4 theta4; vertex 0 (core degree 3) f = x_a & (x_b xor x_c); chi = 0", g, [0],
                 build(g, {}, {0: f})))
    for label, g, W, cnf in rows:
        core = two_core_vertices(g)
        c = cyclomatic_number(g)
        cv = cov(g, [w for w in W if w in core])     # off-core vertices have no core edges: cost 0
        vals = []
        for e in ENGINES:
            sb = sb_gauss(cnf, brute=True, engine=e)
            assert sb == sb_gauss(cnf, engine=e)
            vals.append(f"{e}={sb}")
        out.append(f"  {label}: |E|={g.num_edges()}, c={c}, W in 2-core: {all(w in core for w in W)},"
                   f" cov={cv}; sb_gauss: " + ", ".join(vals))
    # B1 mechanism: the branch x_vs = 1 is OPEN for the residual engine and the Lean model, decided for reference
    g = stranding_graph()
    cnf = rows[0][3]
    evs = edge_list(g).index((0, 1))
    verdicts = {}
    for e in ENGINES:
        prop = propagator(e, cnf)
        st, _, _ = prop.closure(1 << evs, 0)
        verdicts[e] = {0: "CONFLICT", 1: "OPEN", 2: "SAT"}[st]
    assert verdicts["residual"] == "OPEN" and verdicts["lean-model"] == "OPEN" and verdicts["reference"] != "OPEN"
    out.append(f"  B1 branch x_vs = 1 (the cover edge set to 1): " + ", ".join(f"{e}={v}" for e, v in verdicts.items()))
    # B4 mechanism: the branch x_a = 0 (x_a = edge (0,1), the first incident edge of vertex 0)
    g = theta4()
    cnf = rows[3][3]
    ea = edge_list(g).index((0, 1))
    verdicts = {}
    for e in ENGINES:
        st, _, _ = propagator(e, cnf).closure(0, 1 << ea)
        verdicts[e] = {0: "CONFLICT", 1: "OPEN", 2: "SAT"}[st]
    assert verdicts["residual"] == "CONFLICT" and verdicts["reference"] == "OPEN"
    out.append(f"  B4 branch x_a = 0: " + ", ".join(f"{e}={v}" for e, v in verdicts.items()))
    g = GR.prism(3)
    c = cyclomatic_number(g)
    cv = cov(g, g.nodes)
    for e in ENGINES:
        found, tried = None, 0
        for trial in range(400):
            tried += 1
            funcs = {v: random_nonaffine(g.degree(v), rng) for v in g.nodes}
            cnf = build(g, {}, funcs)
            sb = sb_gauss(cnf, engine=e)
            if sb > c:
                assert sb_gauss(cnf, brute=True, engine=e) == sb and sb <= cv
                found = sb
                break
        out.append(f"  B5 prism3, every vertex nonlinear (random non-affine), engine {e}: "
                   + (f"sb_gauss={found} > c={c} found after {tried} draws (cov={cv})" if found
                      else f"no sb_gauss > c={c} in {tried} draws"))


def section_C(out):
    out.append("\n[C] One nonlinear vertex v in the 2-core, AND or MAJ with chi(v) = 0 (charge 1 on one other"
               " vertex): sb_gauss vs min(d_v - 1, c), every 2-core vertex of every test graph")
    for e in ENGINES:
        tot = eq = le = 0
        lines = []
        for name, g in TEST_GRAPHS.items():
            core = two_core_vertices(g)
            c = cyclomatic_number(g)
            for v in sorted(core, key=repr):
                ref = next(u for u in g.nodes if u != v)
                d = core_deg(g, v)
                for fname, F in (("AND", AND), ("MAJ", MAJ)):
                    sb = sb_gauss(build(g, {ref: 1}, {v: F(0)}), engine=e)
                    pred = min(d - 1, c)
                    tot += 1
                    eq += (sb == pred)
                    le += (sb <= pred)
                    if sb != pred:
                        lines.append(f"{name}/v{v}/{fname}: d_v={d}, c={c}, sb={sb}")
        assert le == tot
        out.append(f"  engine {e}: {tot} cases; sb_gauss <= min(d_v-1, c) in {le}/{tot}; equality in {eq}/{tot}"
                   + ("" if not lines else "; strict: " + "; ".join(lines)))


def section_D(out, rng):
    out.append("\n[D] Random non-affine vertex functions (uniform among non-affine truth tables), random charges")
    small = ["theta4", "K4", "prism3", "C6"]
    insts = []
    for name in small:
        g = TEST_GRAPHS[name]
        core = sorted(two_core_vertices(g), key=repr)
        cv = cov(g, core)
        for _ in range(40):
            funcs = {v: random_nonaffine(g.degree(v), rng) for v in core}
            chi = {u: rng.randint(0, 1) for u in g.nodes}
            insts.append((build(g, chi, funcs), cv))
    for e in ENGINES:
        viol = sum(1 for cnf, cv in insts if sb_gauss(cnf, engine=e) > cv)
        assert viol == 0
        out.append(f"  every 2-core vertex nonlinear, engine {e}: sb_gauss <= cov(G, W) in"
                   f" {len(insts) - viol}/{len(insts)} instances on {small}")
    insts = []
    for name in small:
        g = TEST_GRAPHS[name]
        c = cyclomatic_number(g)
        for v in sorted(two_core_vertices(g), key=repr):
            d = core_deg(g, v)
            for _ in range(10):
                funcs = {v: random_nonaffine(g.degree(v), rng)}
                chi = {u: rng.randint(0, 1) for u in g.nodes}
                insts.append((build(g, chi, funcs), min(d - 1, c)))
    for e in ENGINES:
        vals = [(sb_gauss(cnf, engine=e), b) for cnf, b in insts]
        viol = sum(1 for sb, b in vals if sb > b)
        below = sum(1 for sb, b in vals if sb < b)
        zero = sum(1 for sb, b in vals if sb == 0)
        assert viol == 0
        out.append(f"  one nonlinear 2-core vertex, engine {e}: sb_gauss <= min(d_v-1, c) in"
                   f" {len(insts) - viol}/{len(insts)} instances on {small}; strictly below in {below}"
                   f" (sb_gauss = 0 in {zero})")


def main():
    rng = random.Random(20261227)
    out = ["Paper B checks (seed 20261227). Engines: lean-model (the Lean `Decided`), residual (the paper's"
           " UP+Gauss), reference (experiments/perturb/engine.py 'up+gauss': original-clause parity detection"
           " with Gauss-to-UP feedback).", "Corroboration on small graphs only; never a proof."]
    section_A(out)
    section_B(out, rng)
    section_C(out)
    section_D(out, rng)
    out.append("\nAll assertions passed.")
    print("\n".join(out))


if __name__ == "__main__":
    main()
