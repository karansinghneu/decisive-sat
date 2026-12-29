"""Validation:
(0) k=0 reproduces pure-Tseitin sb_gauss=0 under both encodings.
(1) direct encoding reproduces the sibling's sb_gauss == cov on known cases.
(2) aux encoding is SAT-equivalent to direct (brute force, projected on edges).
(3) implicit strong_backdoor == brute force for both encodings and both
    aux-treatments (all vars / edge-restricted), on small instances.
"""
from __future__ import annotations

import graphs as G
from engine import (Budget, CompiledCNF, OPEN, cyclomatic_number,
                    evaluate, make_propagator, strong_backdoor,
                    strong_backdoor_bruteforce, two_core_vertices)
import encode


def pick_reference(graph, nonlinear):
    nodes = sorted(graph.nodes, key=repr)
    for v in nodes:
        if v not in set(nonlinear):
            return v
    return nodes[0]


def edge_solutions(cnf, m):
    """Set of satisfying EDGE-projections (bitmask over edge vars) by brute
    force over all variables (edges + aux)."""
    sols = set()
    n = cnf.num_vars
    for a in range(1 << n):
        if evaluate(cnf, a):
            sols.add(a & ((1 << m) - 1))
    return sols


def sb_gauss(cnf, allowed_mask=None):
    cc = CompiledCNF(cnf)
    s, _ = strong_backdoor(make_propagator("up+gauss", cnf, cc), Budget(4_000_000),
                           allowed_mask=allowed_mask)
    return s


def sb_up(cnf, allowed_mask=None):
    cc = CompiledCNF(cnf)
    s, _ = strong_backdoor(make_propagator("up", cnf, cc), Budget(4_000_000),
                           allowed_mask=allowed_mask)
    return s


def main():
    print("=" * 72)
    print("(0) k=0: pure Tseitin reproduces sb_gauss=0, sb_up=cyclomatic (both enc)")
    print("=" * 72)
    base = [("C5", G.cycle(5)), ("K4", G.complete(4)), ("prism3", G.prism(3)),
            ("grid2x3", G.grid(2, 3)), ("wheel4", G.wheel(4))]
    ok = True
    for name, g in base:
        ref = g.nodes[0]
        c = cyclomatic_number(g)
        row = [name, f"c={c}"]
        for enc in ("direct", "aux"):
            cnf = encode.build(g, {ref: 1}, nonlinear=[], func_type="maj", encoding=enc)
            sg = sb_gauss(cnf)
            su = sb_up(cnf)
            row.append(f"{enc}: sb_g={sg} sb_up={su}")
            ok &= (sg == 0 and su == c)
        print("  " + " | ".join(row))
    print("  -->", "PASS" if ok else "FAIL")

    print()
    print("=" * 72)
    print("(1) direct encoding: sb_gauss == cov  (sibling reproduction)")
    print("=" * 72)
    cases = [("grid3x3", G.grid(3, 3)), ("wheel5", G.wheel(5)),
             ("prism4", G.prism(4)), ("K4", G.complete(4))]
    for name, g in cases:
        core = sorted(two_core_vertices(g), key=repr)
        for ft in ("maj", "rand", "and"):
            for k in (1, 2):
                N = core[:k]
                ref = pick_reference(g, N)
                cnf = encode.build(g, {ref: 1}, N, ft, encoding="direct")
                sg = sb_gauss(cnf)
                pred = encode.cov(g, N)
                flag = "OK" if sg == pred else "X"
                print(f"  {name:8} {ft:4} k={k}: sb_g={sg} cov={pred} {flag}")

    print()
    print("=" * 72)
    print("(2) aux SAT-equivalent to direct (edge-projected brute force)")
    print("=" * 72)
    small = [("C5", G.cycle(5)), ("C6", G.cycle(6)), ("K4", G.complete(4)),
             ("prism3", G.prism(3)), ("grid2x3", G.grid(2, 3)), ("bowtie", G.bowtie())]
    allok = True
    for name, g in small:
        core = sorted(two_core_vertices(g), key=repr)
        m = g.num_edges()
        for ft in ("maj", "rand", "and"):
            for k in (1, 2):
                if k > len(core):
                    continue
                N = core[:k]
                ref = pick_reference(g, N)
                cd = encode.build(g, {ref: 1}, N, ft, encoding="direct")
                ca = encode.build(g, {ref: 1}, N, ft, encoding="aux")
                if ca.num_vars > 20:
                    continue
                sd = edge_solutions(cd, m)
                sa = edge_solutions(ca, m)
                same = (sd == sa)
                allok &= same
                if not same:
                    print(f"  MISMATCH {name} {ft} k={k}: |direct|={len(sd)} |aux|={len(sa)}")
    print("  -->", "ALL aux projections match direct" if allok else "MISMATCH FOUND")

    print()
    print("=" * 72)
    print("(3) implicit strong_backdoor == brute force (both enc, both treatments)")
    print("=" * 72)
    allok = True
    nchk = 0
    for name, g in small:
        core = sorted(two_core_vertices(g), key=repr)
        m = g.num_edges()
        for ft in ("maj", "rand", "and"):
            for k in (1,):
                N = core[:k]
                ref = pick_reference(g, N)
                for enc in ("direct", "aux"):
                    cnf = encode.build(g, {ref: 1}, N, ft, encoding=enc)
                    if cnf.num_vars > 16:
                        continue
                    cc = CompiledCNF(cnf)
                    emask = cnf.meta["edge_mask"]
                    for prop in ("up", "up+gauss"):
                        for am in (None, emask):
                            ihs, _ = strong_backdoor(make_propagator(prop, cnf, cc),
                                                     Budget(3_000_000), allowed_mask=am)
                            bf, _ = strong_backdoor_bruteforce(make_propagator(prop, cnf, cc),
                                                               Budget(3_000_000), allowed_mask=am)
                            nchk += 1
                            if ihs != bf:
                                allok = False
                                print(f"  MISMATCH {name} {ft} {enc} {prop} "
                                      f"am={'edge' if am else 'all'}: ihs={ihs} bf={bf}")
    print(f"  checked {nchk}; " + ("ALL MATCH" if allok else "MISMATCHES"))


if __name__ == "__main__":
    main()
