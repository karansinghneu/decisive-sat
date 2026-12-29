"""sb_UP empirical formula + regime analysis, and dt_UP gap behaviour.

Hypothesis for sb_UP (hybrid strong UP backdoor):
    sb_UP(N) == min |S| over edge sets S such that
        (i)  G - S is a forest (feedback edge set, the pure-Tseitin requirement), AND
        (ii) each nonlinear vertex v has <= 1 incident edge outside S.
This reduces to the cyclomatic number c when N is empty.

Also summarises the gauss covering formula by regime, and reports whether
every measured value is <= its covering prediction (upper-bound check).
"""

from __future__ import annotations

import itertools

import graphs as G
from engine import (Budget, CompiledCNF, adaptive_depth, cyclomatic_number,
                    g_forest, is_satisfiable_bruteforce, iter_bits,
                    make_propagator, popcount, strong_backdoor, two_core_vertices)
from perturb import tseitin_perturbed
from analyze import (pick_reference, two_core_edge_set, incident_core_edges,
                     predicted_sb_gauss, _theta_tail, _prism_tails)


def is_forest_after(graph, S):
    """Is G - S acyclic?  S is a set of edge indices."""
    edges = graph.edges
    kept = [edges[i] for i in range(len(edges)) if i not in S]
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in kept:
        ru, rv = find(u), find(v)
        if ru == rv:
            return False
        parent[ru] = rv
    return True


def predicted_sb_up(graph, N):
    """min |S| s.t. (G-S forest) and each v in N keeps <=1 free incident edge."""
    edges = graph.edges
    m = len(edges)
    inc = {}
    for v in N:
        inc[v] = set(i for i, (a, b) in enumerate(edges) if a == v or b == v)
    all_idx = list(range(m))
    for size in range(0, m + 1):
        for S in itertools.combinations(all_idx, size):
            Sset = set(S)
            if not is_forest_after(graph, Sset):
                continue
            if all(len(inc[v] - Sset) <= 1 for v in N):
                return size
    return m


def test_up_formula():
    print("=" * 70)
    print("EMPIRICAL FORMULA for sb_UP:")
    print("  predict = min |S| s.t. (G-S is a forest) AND each nonlinear v keeps <=1 free incident edge")
    print("=" * 70)
    graphs_ = [
        ("prism4", G.prism(4)), ("ladder5", G.ladder(5)),
        ("grid3x3", G.grid(3, 3)), ("K4", G.complete(4)),
        ("wheel5", G.wheel(5)), ("cubic8_s1", G.random_cubic(8, 1)),
        ("theta+tail", _theta_tail()), ("prism3+2tails", _prism_tails()),
    ]
    for ft in ("maj", "rand", "and"):
        print(f"\n func={ft}")
        print(f"  {'graph':14} {'k':>2} {'meas':>4} {'pred':>4} {'match'}")
        tot = mat = le = 0
        for name, g in graphs_:
            if g.num_edges() > 13:
                continue
            core = sorted(two_core_vertices(g), key=repr)
            for k in range(1, min(4, len(core)) + 1):
                N = core[:k]
                ref = pick_reference(g, N)
                cnf = tseitin_perturbed(g, {ref: 1}, N, ft)
                cc = CompiledCNF(cnf)
                meas, _ = strong_backdoor(make_propagator("up", cnf, cc), Budget(4_000_000))
                pred = predicted_sb_up(g, N)
                tot += 1
                mat += int(meas == pred)
                le += int(meas <= pred)
                print(f"  {name:14} {k:>2} {meas:>4} {pred:>4} {'OK' if meas==pred else ('<' if meas<pred else '>')}")
        print(f"  --> {ft}: exact {mat}/{tot}, meas<=pred {le}/{tot}")


def upper_bound_and_regime():
    """Confirm sb_gauss <= covering everywhere; split match rate by regime."""
    print()
    print("=" * 70)
    print("sb_gauss covering: upper-bound check + regime split")
    print("=" * 70)
    graphs_ = [
        ("prism4", G.prism(4), "generic"), ("prism5", G.prism(5), "generic"),
        ("ladder5", G.ladder(5), "generic"), ("grid3x3", G.grid(3, 3), "generic"),
        ("K4", G.complete(4), "generic"), ("wheel5", G.wheel(5), "generic"),
        ("cubic8_s1", G.random_cubic(8, 1), "generic"),
        ("cubic10_s2", G.random_cubic(10, 2), "generic"),
        ("theta+tail", _theta_tail(), "low-c"),
        ("prism3+2tails", _prism_tails(), "low-c"),
    ]
    stats = {}
    all_le = True
    collapse = 0  # meas<pred due to UNSAT-collapse
    for ft in ("maj", "rand", "and"):
        for name, g, regime in graphs_:
            core = sorted(two_core_vertices(g), key=repr)
            for k in range(1, min(5, len(core)) + 1):
                N = core[:k]
                ref = pick_reference(g, N)
                cnf = tseitin_perturbed(g, {ref: 1}, N, ft)
                cc = CompiledCNF(cnf)
                meas, _ = strong_backdoor(make_propagator("up+gauss", cnf, cc), Budget(4_000_000))
                pred = predicted_sb_gauss(g, N)
                sat = is_satisfiable_bruteforce(cnf) if cnf.num_vars <= 20 else None
                all_le &= (meas <= pred)
                key = (ft, regime)
                s = stats.setdefault(key, [0, 0])
                s[0] += int(meas == pred)
                s[1] += 1
                if meas < pred and sat is False:
                    collapse += 1
    print(f"  upper bound sb_gauss <= covering holds everywhere: {all_le}")
    print(f"  of all under-predictions, {collapse} coincide with UNSAT-collapse instances")
    print(f"\n  {'func':6}{'regime':10}{'exact/total':>14}")
    for (ft, regime), (hit, tot) in sorted(stats.items()):
        print(f"  {ft:6}{regime:10}{f'{hit}/{tot}':>14}")


def dt_gap_summary():
    print()
    print("=" * 70)
    print("dt_UP gap (dt_UP - g_forest) across the generic k-sweeps")
    print("=" * 70)
    graphs_ = [("prism4", G.prism(4)), ("prism5", G.prism(5)),
               ("ladder5", G.ladder(5)), ("grid3x3", G.grid(3, 3)),
               ("K4", G.complete(4)), ("cubic8_s1", G.random_cubic(8, 1)),
               ("cubic10_s2", G.random_cubic(10, 2))]
    for ft in ("and", "maj", "rand"):
        print(f"\n func={ft}  (dt_gap as k=0..5)")
        for name, g in graphs_:
            gf = g_forest(g)
            core = sorted(two_core_vertices(g), key=repr)
            gaps = []
            for k in range(0, min(5, len(core)) + 1):
                N = core[:k]
                ref = pick_reference(g, N)
                cnf = tseitin_perturbed(g, {ref: 1}, N, ft)
                cc = CompiledCNF(cnf)
                dt = adaptive_depth(make_propagator("up", cnf, cc), Budget(5_000_000))
                gaps.append(dt - gf)
            print(f"  {name:12} g_forest={gf}  dt_gap={gaps}")


if __name__ == "__main__":
    test_up_formula()
    upper_bound_and_regime()
    dt_gap_summary()
