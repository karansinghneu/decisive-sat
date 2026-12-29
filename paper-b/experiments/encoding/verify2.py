"""Scaling cross-check: confirm the surprising aux-encoding sb_gauss numbers
(both aux_edge > dir and aux_edge < dir) are REAL by comparing the implicit
hitting-set value to exact brute-force subset enumeration, EDGE-RESTRICTED
(feasible since edges <= ~13).  Also re-confirm k=1 robustness.
"""
from __future__ import annotations

import graphs as G
from engine import (Budget, CompiledCNF, make_propagator, strong_backdoor,
                    strong_backdoor_bruteforce, two_core_vertices)
import encode


def pick_reference(graph, nonlinear):
    nodes = sorted(graph.nodes, key=repr)
    for v in nodes:
        if v not in set(nonlinear):
            return v
    return nodes[0]


CASES = [
    # (graph, func, k)  -- chosen where aux_edge diverges from dir
    ("prism3", G.prism(3), "maj", 3),
    ("prism3", G.prism(3), "maj", 4),
    ("grid3x3", G.grid(3, 3), "maj", 3),
    ("K4", G.complete(4), "maj", 3),
    ("C6", G.cycle(6), "and", 3),
    ("ladder5", G.ladder(5), "rand", 2),   # aux < dir
    ("grid2x3", G.grid(2, 3), "rand", 3),  # aux < dir (=0)
    ("K4", G.complete(4), "maj", 4),       # aux < dir
    # k=1 robustness
    ("prism4", G.prism(4), "maj", 1),
    ("wheel5", G.wheel(5), "maj", 1),
    ("grid3x3", G.grid(3, 3), "and", 1),
]


def main():
    print("Edge-restricted sb_gauss: implicit (ihs) vs brute force (bf), aux encoding")
    print(f"  {'graph':10} {'func':4} {'k':>2} {'dir':>4} {'aux_ihs':>7} {'aux_bf':>6} {'match':>6}")
    allok = True
    for name, g, ft, k in CASES:
        core = sorted(two_core_vertices(g), key=repr)
        N = core[:k]
        ref = pick_reference(g, N)
        cd = encode.build(g, {ref: 1}, N, ft, encoding="direct")
        ca = encode.build(g, {ref: 1}, N, ft, encoding="aux")
        emask = ca.meta["edge_mask"]
        dcc = CompiledCNF(cd)
        acc = CompiledCNF(ca)
        sdir, _ = strong_backdoor(make_propagator("up+gauss", cd, dcc), Budget(8_000_000),
                                  allowed_mask=cd.meta["edge_mask"])
        aihs, _ = strong_backdoor(make_propagator("up+gauss", ca, acc), Budget(8_000_000),
                                  allowed_mask=emask)
        abf, _ = strong_backdoor_bruteforce(make_propagator("up+gauss", ca, acc),
                                            Budget(40_000_000), allowed_mask=emask)
        ok = (aihs == abf)
        allok &= ok
        print(f"  {name:10} {ft:4} {k:>2} {sdir:>4} {aihs:>7} {abf:>6} {'OK' if ok else 'X':>6}")
    print("-->", "ALL implicit == brute (edge-restricted, aux)" if allok else "MISMATCH")


if __name__ == "__main__":
    main()
