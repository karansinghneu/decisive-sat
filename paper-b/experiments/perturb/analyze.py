"""Verification + empirical-formula analysis.

(1) Cross-check the implicit-hitting-set strong backdoors (sb_UP, sb_gauss)
    against brute-force subset enumeration, and SAT against brute force, on a
    sample of perturbed instances.  Also cross-check adaptive_depth against an
    independent brute-force decision-tree-depth solver.
(2) Test the exact empirical correction formula for sb_gauss:
        sb_gauss(nonlinear set N) == min |S| over edge sets S such that every
        v in N has at most ONE incident edge outside S
                 (equivalently |incident_2core(v) \\ S| <= 1 for v in N),
    restricted to 2-core edges.  (Conjecture, MAJ/rand; AND is the exception.)
"""

from __future__ import annotations

import itertools

import graphs as G
from engine import (Budget, CompiledCNF, CONFLICT, OPEN, SAT, adaptive_depth,
                    cyclomatic_number, g_forest, is_satisfiable_bruteforce,
                    iter_bits, make_propagator, strong_backdoor,
                    strong_backdoor_bruteforce, two_core_vertices)
from perturb import tseitin_perturbed


def pick_reference(graph, nonlinear):
    nodes = sorted(graph.nodes, key=repr)
    for v in nodes:
        if v not in set(nonlinear):
            return v
    return nodes[0]


def brute_tree_depth(prop, budget=None):
    """Independent brute-force min decision-tree depth (no memo bounds tricks)."""
    from functools import lru_cache
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 0

    @lru_cache(maxsize=None)
    def depth(t, f):
        best = None
        for var in prop.branch_candidates(t, f):
            s0, t0_, f0_ = prop.extend(t, f, var, False)
            d0 = 0 if s0 != OPEN else depth(t0_, f0_)
            s1, t1_, f1_ = prop.extend(t, f, var, True)
            d1 = 0 if s1 != OPEN else depth(t1_, f1_)
            cand = 1 + max(d0, d1)
            if best is None or cand < best:
                best = cand
        return best

    try:
        return depth(t0, f0)
    finally:
        depth.cache_clear()


def verify_sample():
    print("=" * 70)
    print("VERIFICATION: implicit methods vs brute force on perturbed instances")
    print("=" * 70)
    cases = [
        ("C5", G.cycle(5)), ("tadpole(5,3)", G.tadpole(5, 3)),
        ("theta(3,3,2)", G.theta(3, 3, 2)), ("K4", G.complete(4)),
        ("prism3", G.prism(3)), ("grid2x3", G.grid(2, 3)),
        ("bowtie", G.bowtie()), ("wheel4", G.wheel(4)),
    ]
    ok = True
    n_checked = 0
    for name, g in cases:
        if g.num_edges() > 11:
            continue
        core = sorted(two_core_vertices(g), key=repr)
        for ft in ("and", "maj", "rand"):
            for k in (1, 2):
                if k > len(core):
                    continue
                N = core[:k]
                ref = pick_reference(g, N)
                cnf = tseitin_perturbed(g, {ref: 1}, N, ft)
                cc = CompiledCNF(cnf)
                # sb_UP
                a1, _ = strong_backdoor(make_propagator("up", cnf, cc), Budget(3_000_000))
                b1, _ = strong_backdoor_bruteforce(make_propagator("up", cnf, cc), Budget(3_000_000))
                # sb_gauss
                a2, _ = strong_backdoor(make_propagator("up+gauss", cnf, cc), Budget(3_000_000))
                b2, _ = strong_backdoor_bruteforce(make_propagator("up+gauss", cnf, cc), Budget(3_000_000))
                # dt_UP
                d1 = adaptive_depth(make_propagator("up", cnf, cc), Budget(3_000_000))
                d2 = brute_tree_depth(make_propagator("up", cnf, cc))
                good = (a1 == b1) and (a2 == b2) and (d1 == d2)
                ok &= good
                n_checked += 1
                if not good:
                    print(f"  MISMATCH {name} {ft} k={k}: sb_UP ihs={a1} bf={b1}; "
                          f"sb_g ihs={a2} bf={b2}; dt id={d1} bf={d2}")
    print(f"  checked {n_checked} perturbed instances; "
          f"{'ALL MATCH' if ok else 'MISMATCHES FOUND'}")
    return ok


def two_core_edge_set(graph):
    """Set of edge-index for edges in the 2-core (both endpoints in 2-core
    AND edge not a bridge off the core)."""
    core = two_core_vertices(graph)
    edges = graph.edges
    core_edges = set()
    for i, (u, v) in enumerate(edges):
        if u in core and v in core:
            core_edges.add(i)
    return core_edges, edges


def incident_core_edges(graph, vertex, core_edges, edges):
    inc = set()
    for i in core_edges:
        u, v = edges[i]
        if u == vertex or v == vertex:
            inc.add(i)
    return inc


def predicted_sb_gauss(graph, N):
    """min |S| (S subset of 2-core edges) s.t. each v in N has <=1 incident
    2-core edge outside S.  Exact, by subset search over the relevant edges."""
    core_edges, edges = two_core_edge_set(graph)
    inc = {v: incident_core_edges(graph, v, core_edges, edges) for v in N}
    # only edges incident to some nonlinear vertex matter
    relevant = set()
    for v in N:
        relevant |= inc[v]
    relevant = sorted(relevant)
    # requirement: for each v, |inc[v] \ S| <= 1  <=>  |inc[v] ∩ S| >= deg_core(v)-1
    need = {v: max(0, len(inc[v]) - 1) for v in N}
    best = None
    rel = relevant
    # branch over subsets by size
    for size in range(0, len(rel) + 1):
        if best is not None:
            break
        for S in itertools.combinations(rel, size):
            Sset = set(S)
            if all(len(inc[v] & Sset) >= need[v] for v in N):
                best = size
                break
    return best if best is not None else 0


def test_gauss_formula():
    print()
    print("=" * 70)
    print("EMPIRICAL FORMULA for sb_gauss: covering of 2-core edges")
    print("  predict = min |S<=2core edges| s.t. each nonlinear v keeps <=1 free incident 2-core edge")
    print("=" * 70)
    graphs_ = [
        ("prism4", G.prism(4)), ("prism5", G.prism(5)),
        ("ladder5", G.ladder(5)), ("grid3x3", G.grid(3, 3)),
        ("K4", G.complete(4)), ("wheel5", G.wheel(5)),
        ("cubic8_s1", G.random_cubic(8, 1)), ("cubic10_s2", G.random_cubic(10, 2)),
        ("theta+tail", _theta_tail()), ("prism3+2tails", _prism_tails()),
    ]
    for ft in ("maj", "rand", "and"):
        print(f"\n func={ft}   (match = measured sb_gauss == predicted covering)")
        print(f"  {'graph':14} {'k':>2} {'meas':>4} {'pred':>4}  {'match'}")
        total = match = 0
        for name, g in graphs_:
            core = sorted(two_core_vertices(g), key=repr)
            for k in range(1, min(5, len(core)) + 1):
                N = core[:k]
                ref = pick_reference(g, N)
                cnf = tseitin_perturbed(g, {ref: 1}, N, ft)
                cc = CompiledCNF(cnf)
                meas, _ = strong_backdoor(make_propagator("up+gauss", cnf, cc), Budget(4_000_000))
                pred = predicted_sb_gauss(g, N)
                m = (meas == pred)
                total += 1
                match += int(m)
                flag = "OK" if m else "X"
                print(f"  {name:14} {k:>2} {meas:>4} {pred:>4}  {flag}")
        print(f"  --> {ft}: {match}/{total} match")


def _theta_tail():
    g = G.theta(3, 3, 3)
    g.add_edge("S", ("tail", 0))
    g.add_edge(("tail", 0), ("tail", 1))
    return g


def _prism_tails():
    g = G.prism(3)
    g.add_edge(("a", 0), ("t", 0))
    g.add_edge(("t", 0), ("t", 1))
    return g


if __name__ == "__main__":
    verify_sample()
    test_gauss_formula()
