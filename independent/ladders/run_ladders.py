#!/usr/bin/env python3
"""Exact circular-ladder and ladder-segment values with the fresh solver.
usage: run_ladders.py circ|seg kmin kmax"""
import sys, time
from gsolver import Solver, circular_ladder, ladder_segment, C1, s_rec, LB

kind, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
S = Solver()  # shared transposition table across k (sound: values are graph invariants)
for k in range(a, b + 1):
    n, E = circular_ladder(k) if kind == "circ" else ladder_segment(k)
    pred = C1(k) if kind == "circ" else s_rec(k)
    c = len(E) - n + 1
    t = time.time(); S.nodes = 0
    v = S.value(n, E)
    dt = time.time() - t
    print(f"{kind} k={k} c={c} LB={LB(c)} exact={v} pred={pred} {'match' if v == pred else 'DIFF'} "
          f"time={dt:.1f}s nodes={S.nodes} memo={len(S.memo)}", flush=True)
