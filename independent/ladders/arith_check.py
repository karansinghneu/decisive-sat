#!/usr/bin/env python3
"""Exact-integer check of the arithmetic lemmas of the proof of Theorem C1 in REPORT.md section 6
(sanity check only; the lemmas are proved by hand there)."""
from potential_check import f
from gsolver import s_rec
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
def clog2(x):  # ceil(log2 x), x positive int
    return (x - 1).bit_length()
def clog2_frac(p, q):  # ceil(log2(p/q))
    t = 0
    while (q << t) < p: t += 1
    while t > 0 and (q << (t - 1)) >= p: t -= 1
    return t if p >= q else -min(tt for tt in range(0, 64) if (p << tt) >= q) + 0  # only for p<q
bad = 0
for M in range(3, N + 1):
    if 2 * f(M - 1) < f(M): bad += 1; print("rung constraint fails", M)
    for j in range(1, M // 2 + 1):
        if 2 * (f(j) + f(M - j)) < f(M): bad += 1; print("split constraint fails", M, j); break
for L in range(2, 20 * N):
    a = clog2(f(L)); b = s_rec(L); c = clog2(L) + max(0, clog2_frac(L, 3))
    if not (a == b == c): bad += 1; print("closed form mismatch", L, a, b, c)
print("arith checks done, failures =", bad)
