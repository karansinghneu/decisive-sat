"""Validation: k=0 (pure odd-charge Tseitin) must reproduce the known equalities
    dt_UP = g_forest,  sb_UP = cyclomatic number c,  sb_gauss = 0.
Also cross-checks strong_backdoor (implicit hitting set) against brute force,
and cross-checks the gauss XOR-detector does not misfire on the pure formula.
"""

from __future__ import annotations

import graphs as G
from engine import (Budget, CompiledCNF, adaptive_depth, cyclomatic_number,
                    g_forest, g_edgeless, is_satisfiable_bruteforce,
                    make_propagator, strong_backdoor, strong_backdoor_bruteforce)
from perturb import odd_charges, tseitin_perturbed


def measures_pure(graph, name):
    charges = odd_charges(graph)
    cnf = tseitin_perturbed(graph, charges, nonlinear=[], func_type="xor")
    cc = CompiledCNF(cnf)
    up = make_propagator("up", cnf, cc)
    gauss = make_propagator("up+gauss", cnf, cc)
    dt = adaptive_depth(up, Budget(6_000_000))
    sbup, _ = strong_backdoor(up, Budget(6_000_000))
    sbg, _ = strong_backdoor(gauss, Budget(6_000_000))
    gf = g_forest(graph)
    c = cyclomatic_number(graph)
    sat = is_satisfiable_bruteforce(cnf) if cnf.num_vars <= 20 else None
    return dict(name=name, m=cnf.num_vars, c=c, g_forest=gf, g_edgeless=g_edgeless(graph),
                dt_UP=dt, sb_UP=sbup, sb_gauss=sbg, sat=sat)


def check_sb_bruteforce(graph, name):
    """Cross-check implicit-hitting-set sb_UP vs brute-force on small graphs."""
    charges = odd_charges(graph)
    cnf = tseitin_perturbed(graph, charges, nonlinear=[], func_type="xor")
    cc = CompiledCNF(cnf)
    up = make_propagator("up", cnf, cc)
    a, _ = strong_backdoor(up, Budget(4_000_000))
    b, _ = strong_backdoor_bruteforce(up, Budget(4_000_000))
    return a == b, a, b


SUITE = [
    ("C4", G.cycle(4)), ("C5", G.cycle(5)), ("C6", G.cycle(6)), ("C8", G.cycle(8)),
    ("tadpole(4,2)", G.tadpole(4, 2)), ("tadpole(5,3)", G.tadpole(5, 3)),
    ("theta(2,2,2)", G.theta(2, 2, 2)), ("theta(3,3,2)", G.theta(3, 3, 2)),
    ("K4", G.complete(4)),
    ("prism3", G.prism(3)), ("prism4", G.prism(4)), ("prism5", G.prism(5)),
    ("ladder4", G.ladder(4)), ("ladder5", G.ladder(5)),
    ("grid2x3", G.grid(2, 3)), ("grid3x3", G.grid(3, 3)),
    ("wheel4", G.wheel(4)), ("wheel5", G.wheel(5)),
    ("bowtie", G.bowtie()),
    ("cubic6_s1", G.random_cubic(6, 1)), ("cubic8_s1", G.random_cubic(8, 1)),
    ("cubic10_s2", G.random_cubic(10, 2)),
]


def main():
    print(f"{'graph':14} {'m':>3} {'c':>3} {'g_for':>5} {'g_edg':>5} "
          f"{'dt_UP':>5} {'sb_UP':>5} {'sb_g':>4} {'sat':>5}  checks")
    all_ok = True
    for name, g in SUITE:
        if not g.is_connected():
            print(f"{name}: NOT CONNECTED, skipped")
            continue
        r = measures_pure(g, name)
        c1 = (r["dt_UP"] == r["g_forest"])
        c2 = (r["sb_UP"] == r["c"])
        c3 = (r["sb_gauss"] == 0)
        ok = c1 and c2 and c3
        all_ok &= ok
        flags = ("" if c1 else " dt!=g_forest") + ("" if c2 else " sb_UP!=c") + \
                ("" if c3 else " sb_gauss!=0")
        print(f"{name:14} {r['m']:>3} {r['c']:>3} {r['g_forest']:>5} {r['g_edgeless']:>5} "
              f"{r['dt_UP']:>5} {r['sb_UP']:>5} {r['sb_gauss']:>4} {str(r['sat']):>5}  "
              f"{'OK' if ok else 'FAIL'+flags}")
    print()
    # brute-force cross-check of sb_UP on the smaller graphs
    print("sb_UP implicit-hitting-set vs brute force:")
    for name, g in SUITE:
        if g.num_edges() <= 12 and g.is_connected():
            same, a, b = check_sb_bruteforce(g, name)
            print(f"  {name:14} ihs={a} bf={b} {'OK' if same else 'MISMATCH'}")
            all_ok &= same
    print()
    print("VALIDATION:", "ALL OK" if all_ok else "FAILURES PRESENT")
    return all_ok


if __name__ == "__main__":
    main()
