"""Main experiment: compare sb_gauss and sb_up under the DIRECT (no-aux) and
AUXILIARY-VARIABLE (Tseitin circuit) encodings of the nonlinear vertices, on
the same instances, against cov(G,W).

For the aux encoding sb_gauss / sb_up are measured under two treatments:
  (all)  backdoor may include auxiliary variables
  (edge) backdoor restricted to the original edge variables

Also: a local stalling/forcing mechanism check (does UP still force the last
edge through the gate aux variables?), and p/charge/function stability.
"""
from __future__ import annotations

import graphs as G
from engine import (Budget, BudgetExceeded, CompiledCNF, OPEN, CONFLICT, SAT,
                    cyclomatic_number, is_satisfiable_bruteforce, make_propagator,
                    strong_backdoor, two_core_vertices)
import encode

BUD = 12_000_000


def pick_reference(graph, nonlinear):
    nodes = sorted(graph.nodes, key=repr)
    for v in nodes:
        if v not in set(nonlinear):
            return v
    return nodes[0]


def sb(cnf, prop, allowed_mask=None):
    try:
        cc = CompiledCNF(cnf)
        s, _ = strong_backdoor(make_propagator(prop, cnf, cc), Budget(BUD),
                               allowed_mask=allowed_mask)
        return s
    except BudgetExceeded:
        return None


def fmt(x):
    return "--" if x is None else str(x)


SUITE = [
    ("C6", G.cycle(6)),
    ("prism3", G.prism(3)),
    ("prism4", G.prism(4)),
    ("prism5", G.prism(5)),
    ("ladder5", G.ladder(5)),
    ("grid2x3", G.grid(2, 3)),
    ("grid3x3", G.grid(3, 3)),
    ("K4", G.complete(4)),
    ("wheel5", G.wheel(5)),
    ("cubic8_s1", G.random_cubic(8, 1)),
    ("cubic10_s2", G.random_cubic(10, 2)),
    ("theta+tail", G.theta_tail()),
    ("prism3+2tails", G.prism_tails()),
]


def table_gauss(funcs=("maj", "rand", "and"), kmax=5):
    print("=" * 96)
    print("SB_GAUSS: direct vs aux(all vars) vs aux(edge-restricted) vs cov(G,W)")
    print("=" * 96)
    summary = {}
    for ft in funcs:
        print(f"\n func={ft}")
        print(f"  {'graph':14} {'k':>2} {'cov':>4} {'dir':>4} {'aux_all':>7} {'aux_edge':>8}"
              f" {'nAux':>5}  {'dir=cov':>7} {'auxE=cov':>8} {'auxE=dir':>8}")
        agg = {"dir_cov": [0, 0], "auxE_cov": [0, 0], "auxE_dir": [0, 0], "auxA_le_dir": [0, 0]}
        for name, g in SUITE:
            core = sorted(two_core_vertices(g), key=repr)
            for k in range(1, min(kmax, len(core)) + 1):
                N = core[:k]
                ref = pick_reference(g, N)
                cd = encode.build(g, {ref: 1}, N, ft, encoding="direct")
                ca = encode.build(g, {ref: 1}, N, ft, encoding="aux")
                emask = ca.meta["edge_mask"]
                cov = encode.cov(g, N)
                sgd = sb(cd, "up+gauss")
                sga_all = sb(ca, "up+gauss")
                sga_edge = sb(ca, "up+gauss", emask)
                naux = ca.meta["num_aux"]
                def eq(a, b):
                    return "" if (a is None or b is None) else ("OK" if a == b else "X")
                r1, r2, r3 = eq(sgd, cov), eq(sga_edge, cov), eq(sga_edge, sgd)
                for key, (a, b) in (("dir_cov", (sgd, cov)), ("auxE_cov", (sga_edge, cov)),
                                    ("auxE_dir", (sga_edge, sgd))):
                    if a is not None and b is not None:
                        agg[key][1] += 1
                        agg[key][0] += int(a == b)
                if sga_all is not None and sgd is not None:
                    agg["auxA_le_dir"][1] += 1
                    agg["auxA_le_dir"][0] += int(sga_all <= sgd)
                print(f"  {name:14} {k:>2} {cov:>4} {fmt(sgd):>4} {fmt(sga_all):>7}"
                      f" {fmt(sga_edge):>8} {naux:>5}  {r1:>7} {r2:>8} {r3:>8}")
        summary[ft] = agg
        for key, (m, t) in agg.items():
            print(f"    {key}: {m}/{t}")
    print("\n  OVERALL match rates (across funcs):")
    for ft, agg in summary.items():
        print(f"    {ft}: dir=cov {agg['dir_cov'][0]}/{agg['dir_cov'][1]}"
              f"  auxEdge=cov {agg['auxE_cov'][0]}/{agg['auxE_cov'][1]}"
              f"  auxEdge=dir {agg['auxE_dir'][0]}/{agg['auxE_dir'][1]}"
              f"  auxAll<=dir {agg['auxA_le_dir'][0]}/{agg['auxA_le_dir'][1]}")


def table_up(funcs=("maj", "rand", "and"), kmax=5):
    print()
    print("=" * 96)
    print("SB_UP: direct vs aux(all) vs aux(edge).  (c = cyclomatic number)")
    print("=" * 96)
    for ft in funcs:
        print(f"\n func={ft}")
        print(f"  {'graph':14} {'k':>2} {'c':>3} {'dir':>4} {'aux_all':>7} {'aux_edge':>8}")
        for name, g in SUITE:
            core = sorted(two_core_vertices(g), key=repr)
            c = cyclomatic_number(g)
            for k in range(1, min(kmax, len(core)) + 1):
                N = core[:k]
                ref = pick_reference(g, N)
                cd = encode.build(g, {ref: 1}, N, ft, encoding="direct")
                ca = encode.build(g, {ref: 1}, N, ft, encoding="aux")
                emask = ca.meta["edge_mask"]
                sud = sb(cd, "up")
                sua_all = sb(ca, "up")
                sua_edge = sb(ca, "up", emask)
                print(f"  {name:14} {k:>2} {c:>3} {fmt(sud):>4} {fmt(sua_all):>7} {fmt(sua_edge):>8}")


def mechanism():
    """Local forcing check for a SINGLE isolated vertex constraint under each
    encoding: over all 'd-1 incident edges fixed' states, does the propagator
    (UP) FORCE the last edge (or conflict) rather than STALL (leave it open)?

    This isolates whether the aux gate variables preserve the forcing behaviour
    that lets gauss/UP decide once deg-1 edges are fixed.
    """
    print()
    print("=" * 96)
    print("MECHANISM: single isolated vertex, d-1 edges fixed -> does UP decide the last edge?")
    print("  stall fraction = fraction of (d-1)-fixed states where last edge stays OPEN under UP")
    print("=" * 96)
    import itertools
    from engine import CNF
    print(f"  {'func':5} {'d':>2} {'chi':>3} | {'direct stall':>12} {'aux stall':>10}"
          f" {'aux-forces-all-edges-when-direct-does':>38}")
    for ft in ("xor", "and", "maj", "rand"):
        for d in (2, 3, 4):
            for chi in (0, 1):
                edge_vars = list(range(1, d + 1))
                # direct
                cd = CNF.build(d, encode.direct_vertex_clauses(edge_vars, ft, chi), "v")
                # aux
                cl, nxt, aux = encode.aux_vertex_clauses(edge_vars, ft, chi, d + 1)
                ca = CNF.build(nxt - 1, cl, "v")
                emask = (1 << d) - 1

                def stall_frac(cnf):
                    cc = CompiledCNF(cnf)
                    prop = make_propagator("up", cnf, cc)
                    stalls = 0
                    total = 0
                    for last in range(d):
                        others = [i for i in range(d) if i != last]
                        for bits in itertools.product((0, 1), repeat=d - 1):
                            t = f = 0
                            for idx, b in zip(others, bits):
                                if b:
                                    t |= 1 << idx
                                else:
                                    f |= 1 << idx
                            st, t2, f2 = prop.closure(t, f)
                            total += 1
                            if st == OPEN and not ((t2 | f2) >> last & 1):
                                stalls += 1
                    return stalls, total

                sd, td = stall_frac(cd)
                sa, ta = stall_frac(ca)
                print(f"  {ft:5} {d:>2} {chi:>3} | {sd/td:12.3f} {sa/ta:10.3f}"
                      f" {'(same stall set? ' + ('YES' if sd==sa else 'NO') + ')':>38}")


def stability():
    """p / charge / function stability under the AUX encoding: does
    sb_gauss(aux, edge) still track cov as charge and reference vary?"""
    print()
    print("=" * 96)
    print("STABILITY (aux encoding): sb_gauss(edge) vs cov as charge/ref/seed vary")
    print("=" * 96)
    tests = [("grid3x3", G.grid(3, 3)), ("wheel5", G.wheel(5)), ("prism4", G.prism(4)),
             ("K4", G.complete(4))]
    print("  charge sensitivity: put charge 1 on the perturbed vertex itself vs elsewhere")
    for name, g in tests:
        core = sorted(two_core_vertices(g), key=repr)
        v = core[0]
        for ft in ("maj", "rand", "and"):
            # charge 0 on v (ref elsewhere)
            ref = pick_reference(g, [v])
            ca0 = encode.build(g, {ref: 1}, [v], ft, encoding="aux")
            # charge 1 on v
            ca1 = encode.build(g, {v: 1}, [v], ft, encoding="aux")
            e0, e1 = ca0.meta["edge_mask"], ca1.meta["edge_mask"]
            s0 = sb(ca0, "up+gauss", e0)
            s1 = sb(ca1, "up+gauss", e1)
            cov = encode.cov(g, [v])
            print(f"  {name:8} {ft:4} v={str(v):10} cov={cov} "
                  f"chi0:sb_gE={fmt(s0)} chi1:sb_gE={fmt(s1)}")
    print("\n  rand-seed sensitivity (aux edge sb_gauss), single vertex:")
    for name, g in [("grid3x3", G.grid(3, 3)), ("K4", G.complete(4)), ("prism4", G.prism(4))]:
        core = sorted(two_core_vertices(g), key=repr)
        v = core[0]
        ref = pick_reference(g, [v])
        cov = encode.cov(g, [v])
        row = []
        for seed in (2026, 7, 99, 1234):
            ca = encode.build(g, {ref: 1}, [v], "rand", encoding="aux", seed=seed)
            row.append(fmt(sb(ca, "up+gauss", ca.meta["edge_mask"])))
        print(f"  {name:8} cov={cov}  seeds[2026,7,99,1234] edge sb_gauss = {row}")


if __name__ == "__main__":
    table_gauss()
    table_up()
    mechanism()
    stability()
