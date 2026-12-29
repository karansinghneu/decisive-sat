"""Main experiment: measure dt_UP, sb_UP, sb_gauss on hybrid Tseitin formulas as
a function of k (number of nonlinear vertices), which vertices, and the
nonlinear function type.  Produces the k-sweep, position-effect and
degree-effect tables, and tries to fit an empirical correction formula.

Charge convention: charge 1 on a fixed reference vertex that is NEVER perturbed
(the first non-perturbed node in a stable order), 0 elsewhere.  So every
perturbed vertex has charge chi=0.  (Charge sensitivity is probed separately.)
"""

from __future__ import annotations

import itertools

import graphs as G
from engine import (Budget, BudgetExceeded, CompiledCNF, adaptive_depth,
                    cyclomatic_number, g_forest, is_satisfiable_bruteforce,
                    make_propagator, strong_backdoor, two_core_vertices,
                    weak_backdoor, SAT, CONFLICT)
from perturb import tseitin_perturbed

BUDGET = 6_000_000


def _safe(fn):
    try:
        return fn()
    except BudgetExceeded:
        return None


def pick_reference(graph, nonlinear):
    nodes = sorted(graph.nodes, key=repr)
    for v in nodes:
        if v not in set(nonlinear):
            return v
    return nodes[0]


def measure(graph, nonlinear, func_type, seed=2026, do_weak=True):
    nonlinear = list(nonlinear)
    ref = pick_reference(graph, nonlinear)
    charges = {ref: 1}
    cnf = tseitin_perturbed(graph, charges, nonlinear, func_type, seed)
    cc = CompiledCNF(cnf)
    up = make_propagator("up", cnf, cc)
    gauss = make_propagator("up+gauss", cnf, cc)
    status0 = up.closure(0, 0)[0]
    sat = is_satisfiable_bruteforce(cnf) if cnf.num_vars <= 20 else None
    dt = _safe(lambda: adaptive_depth(make_propagator("up", cnf, cc), Budget(BUDGET)))
    sbup = _safe(lambda: strong_backdoor(make_propagator("up", cnf, cc), Budget(BUDGET))[0])
    sbg = _safe(lambda: strong_backdoor(make_propagator("up+gauss", cnf, cc), Budget(BUDGET))[0])
    wk = None
    if do_weak and sat:
        wk = _safe(lambda: weak_backdoor(make_propagator("up", cnf, cc), Budget(BUDGET)))
    return dict(m=cnf.num_vars, c=cyclomatic_number(graph), g_forest=g_forest(graph),
                dt_UP=dt, sb_UP=sbup, sb_gauss=sbg, weak=wk, sat=sat)


# --------------------------------------------------------------------------- #
# Experiment A: k-sweep (perturb increasing sets of 2-core vertices)
# --------------------------------------------------------------------------- #
def k_sweep(name, graph, func_types=("and", "maj", "rand"), max_k=4, seed=2026):
    core = sorted(two_core_vertices(graph), key=repr)
    # deterministic perturbation order through the 2-core
    order = core
    rows = []
    c = cyclomatic_number(graph)
    gf = g_forest(graph)
    print(f"\n=== k-sweep: {name}  (m={graph.num_edges()}, c={c}, g_forest={gf}, "
          f"|2-core|={len(core)}) ===")
    print(f"perturbation order (2-core vertices): {order}")
    for ft in func_types:
        print(f"\n  func={ft}")
        print(f"  {'k':>2} {'perturbed':<22} {'dt_UP':>5} {'sb_UP':>5} {'sb_g':>4} "
              f"{'sat':>5}  {'dt-g_for':>8} {'sb-c':>5}")
        for k in range(0, min(max_k, len(order)) + 1):
            chosen = order[:k]
            r = measure(graph, chosen, ft, seed, do_weak=False)
            dgap = None if r["dt_UP"] is None else r["dt_UP"] - gf
            sgap = None if r["sb_UP"] is None else r["sb_UP"] - c
            rows.append(dict(graph=name, func=ft, k=k, chosen=list(chosen), **r,
                             dt_gap=dgap, sb_gap=sgap))
            print(f"  {k:>2} {str(chosen):<22} {str(r['dt_UP']):>5} {str(r['sb_UP']):>5} "
                  f"{str(r['sb_gauss']):>4} {str(r['sat']):>5}  "
                  f"{str(dgap):>8} {str(sgap):>5}")
    return rows


# --------------------------------------------------------------------------- #
# Experiment B: position effect (tree vertex vs 2-core vertex), single k=1
# --------------------------------------------------------------------------- #
def position_effect(name, graph, func_types=("and", "maj", "rand"), seed=2026):
    core = set(two_core_vertices(graph))
    tree_vertices = [v for v in graph.nodes if v not in core]
    core_vertices = sorted(core, key=repr)
    c = cyclomatic_number(graph)
    gf = g_forest(graph)
    print(f"\n=== position effect: {name} (c={c}, g_forest={gf}) ===")
    print(f"  tree vertices: {sorted(tree_vertices, key=repr)}")
    print(f"  2-core vertices: {core_vertices}")
    rows = []
    for ft in func_types:
        print(f"\n  func={ft}  (delta vs pure k=0: dt_UP-g_forest, sb_UP-c)")
        print(f"  {'vertex':<18}{'pos':>6}{'deg':>4} {'dt_UP':>5} {'sb_UP':>5} {'sb_g':>4} "
              f"{'sat':>5} {'dt_gap':>6} {'sb_gap':>6}")
        for v in sorted(graph.nodes, key=repr):
            pos = "tree" if v in tree_vertices else "2core"
            r = measure(graph, [v], ft, seed, do_weak=False)
            dgap = None if r["dt_UP"] is None else r["dt_UP"] - gf
            sgap = None if r["sb_UP"] is None else r["sb_UP"] - c
            rows.append(dict(graph=name, func=ft, vertex=repr(v), pos=pos,
                             deg=graph.degree(v), **r, dt_gap=dgap, sb_gap=sgap))
            print(f"  {repr(v):<18}{pos:>6}{graph.degree(v):>4} {str(r['dt_UP']):>5} "
                  f"{str(r['sb_UP']):>5} {str(r['sb_gauss']):>4} {str(r['sat']):>5} "
                  f"{str(dgap):>6} {str(sgap):>6}")
    return rows


# --------------------------------------------------------------------------- #
# Experiment C: degree effect (single k=1 at vertices of varying degree)
# --------------------------------------------------------------------------- #
def degree_effect(name, graph, func_types=("and", "maj", "rand"), seed=2026):
    c = cyclomatic_number(graph)
    gf = g_forest(graph)
    core = set(two_core_vertices(graph))
    print(f"\n=== degree effect: {name} (c={c}, g_forest={gf}) ===")
    rows = []
    # one representative vertex per (degree, position) present
    reps = {}
    for v in sorted(graph.nodes, key=repr):
        pos = "2core" if v in core else "tree"
        key = (graph.degree(v), pos)
        reps.setdefault(key, v)
    for ft in func_types:
        print(f"\n  func={ft}")
        print(f"  {'deg':>3}{'pos':>7} {'vertex':<16} {'dt_UP':>5} {'sb_UP':>5} {'sb_g':>4} "
              f"{'sat':>5} {'dt_gap':>6} {'sb_gap':>6}")
        for (deg, pos), v in sorted(reps.items()):
            r = measure(graph, [v], ft, seed, do_weak=False)
            dgap = None if r["dt_UP"] is None else r["dt_UP"] - gf
            sgap = None if r["sb_UP"] is None else r["sb_UP"] - c
            rows.append(dict(graph=name, func=ft, deg=deg, pos=pos, vertex=repr(v),
                             **r, dt_gap=dgap, sb_gap=sgap))
            print(f"  {deg:>3}{pos:>7} {repr(v):<16} {str(r['dt_UP']):>5} {str(r['sb_UP']):>5} "
                  f"{str(r['sb_gauss']):>4} {str(r['sat']):>5} {str(dgap):>6} {str(sgap):>6}")
    return rows


# --------------------------------------------------------------------------- #
# Experiment D: charge sensitivity for a single perturbed vertex
# --------------------------------------------------------------------------- #
def charge_sensitivity(name, graph, vertex, func_types=("and", "maj", "rand"), seed=2026):
    c = cyclomatic_number(graph)
    gf = g_forest(graph)
    print(f"\n=== charge sensitivity: {name}, perturb vertex {vertex!r} (deg "
          f"{graph.degree(vertex)}, c={c}, g_forest={gf}) ===")
    print(f"  {'func':5}{'chi':>4} {'dt_UP':>5} {'sb_UP':>5} {'sb_g':>4} {'sat':>5}")
    rows = []
    for ft in func_types:
        for chi in (0, 1):
            ref = pick_reference(graph, [vertex] if chi == 0 else [])
            # put charge chi on the perturbed vertex; keep total linear-ish:
            charges = {vertex: chi}
            if chi == 0:
                charges[ref] = 1
            # if chi==1 on perturbed vertex, add ref=1 too so a linear ref stays odd-ish
            else:
                charges[ref] = 1
            cnf = tseitin_perturbed(graph, charges, [vertex], ft, seed)
            cc = CompiledCNF(cnf)
            dt = _safe(lambda: adaptive_depth(make_propagator("up", cnf, cc), Budget(BUDGET)))
            sbup = _safe(lambda: strong_backdoor(make_propagator("up", cnf, cc), Budget(BUDGET))[0])
            sbg = _safe(lambda: strong_backdoor(make_propagator("up+gauss", cnf, cc), Budget(BUDGET))[0])
            sat = is_satisfiable_bruteforce(cnf) if cnf.num_vars <= 20 else None
            rows.append(dict(graph=name, func=ft, chi=chi, dt_UP=dt, sb_UP=sbup,
                             sb_gauss=sbg, sat=sat))
            print(f"  {ft:5}{chi:>4} {str(dt):>5} {str(sbup):>5} {str(sbg):>4} {str(sat):>5}")
    return rows


def main():
    print("#" * 78)
    print("# HYBRID TSEITIN PERTURBATION EXPERIMENTS")
    print("#" * 78)

    # ---- k-sweep on several families ----
    ksweep_graphs = [
        ("prism4", G.prism(4)),
        ("prism5", G.prism(5)),
        ("ladder5", G.ladder(5)),
        ("grid3x3", G.grid(3, 3)),
        ("K4", G.complete(4)),
        ("wheel5", G.wheel(5)),
        ("cubic8_s1", G.random_cubic(8, 1)),
        ("cubic10_s2", G.random_cubic(10, 2)),
    ]
    all_rows = []
    for name, g in ksweep_graphs:
        all_rows += k_sweep(name, g, max_k=5)

    # ---- position effect: graphs with BOTH tree and 2-core vertices ----
    pos_graphs = [
        ("tadpole(5,3)", G.tadpole(5, 3)),
        ("tadpole(6,2)", G.tadpole(6, 2)),
        ("theta+tail", theta_with_tail()),
        ("prism3+2tails", prism_with_tails()),
    ]
    for name, g in pos_graphs:
        position_effect(name, g)

    # ---- degree effect: graphs with varied degrees ----
    deg_graphs = [
        ("grid3x3", G.grid(3, 3)),     # corner deg2, edge deg3, center deg4
        ("wheel5", G.wheel(5)),        # rim deg3, hub deg5
        ("wheel6", G.wheel(6)),        # rim deg3, hub deg6
    ]
    for name, g in deg_graphs:
        degree_effect(name, g)

    # ---- charge sensitivity ----
    charge_sensitivity("prism4", G.prism(4), ("a", 0))
    charge_sensitivity("grid3x3", G.grid(3, 3), (1, 1))  # center, deg 4

    return all_rows


def theta_with_tail():
    g = G.theta(3, 3, 3)
    # attach a 2-edge tail at hub S
    g.add_edge("S", ("tail", 0))
    g.add_edge(("tail", 0), ("tail", 1))
    return g


def prism_with_tails():
    g = G.prism(3)
    g.add_edge(("a", 0), ("t", 0))
    g.add_edge(("t", 0), ("t", 1))
    return g


if __name__ == "__main__":
    main()
