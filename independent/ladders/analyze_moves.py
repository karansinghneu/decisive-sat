#!/usr/bin/env python3
"""List all optimal first moves (and optimal second moves after a rim cut) for circular ladders,
and optimal first two moves for ladder segments, using the exact solver."""
import sys
from gsolver import Solver, circular_ladder, ladder_segment, C1, s_rec

S = Solver()


def name_circ(k, i):
    return ("r%d" % i) if i < k else ("t%d" % (i - k)) if i < 2 * k else ("b%d" % (i - 2 * k))


def name_seg(L, i):
    if i < L:
        return "r%d" % i
    if i < 2 * L - 1:
        return "t%d" % (i - L)
    return "b%d" % (i - 2 * L + 1)


def val(n, E, removed):
    return S.value(n, [e for j, e in enumerate(E) if j not in removed])


kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
for k in range(4, kmax + 1):
    n, E = circular_ladder(k)
    g = val(n, E, set())
    first = [name_circ(k, i) for i in (0, k)  if val(n, E, {i}) == g - 1]
    # after deleting t0 (index k): which second moves are optimal?
    sec = [name_circ(k, j) for j in range(3 * k) if j != k and val(n, E, {k, j}) == g - 2]
    print(f"circ k={k} g={g} C1={C1(k)} optimal first-move classes={first}; optimal 2nd moves after t0: {sec}", flush=True)
for L in range(4, kmax + 3):
    n, E = ladder_segment(L)
    g = val(n, E, set())
    first = [name_seg(L, i) for i in range(len(E)) if val(n, E, {i}) == g - 1]
    print(f"seg L={L} g={g} s={s_rec(L)} optimal first moves={first}", flush=True)
