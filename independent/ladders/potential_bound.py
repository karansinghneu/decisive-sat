#!/usr/bin/env python3
"""Exploratory (written before the final proof of Theorem C1, REPORT.md section 6): the largest
weight phi* compatible with the rung and split inequalities of the potential argument,
compared with s(L).  Not part of the proof.
phi*(1)=0, phi*(2)=9/2, phi*(M)=min(2 phi*(M-1), min_j 2(phi*(j)+phi*(M-j))) for M>=3 (exact rationals).
Candidate bounds: g(P_L x K2) >= ceil(log2(phi*(L)/(9/4))),  g(C_k x K2) >= ceil(log2(4 phi*(k)/(9/4))).
Compared with s(L) and C1(k)=2+s(k)."""
import sys
from fractions import Fraction as F
from gsolver import s_rec, C1

N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
phi = [F(0), F(0), F(9, 2)]
for M in range(3, N + 1):
    v = 2 * phi[M - 1]
    for j in range(1, M):
        v = min(v, 2 * (phi[j] + phi[M - j]))
    phi.append(v)

def clog2(x):  # ceil(log2 x) for positive Fraction, exact
    t = 0
    while F(2) ** t < x:
        t += 1
    while t > 0 and F(2) ** (t - 1) >= x:
        t -= 1
    return t

sq = lambda L: clog2(F(L * L) / F(9, 4)) if L >= 3 else None
if __name__ == "__main__":
    mism = []
    for L in range(2, N + 1):
        lb = clog2(phi[L] / F(9, 4))
        if lb != s_rec(L):
            mism.append(L)
        if L <= 40 or lb != s_rec(L) and L < 80:
            print(f"L={L} phi*={phi[L]} seg_LB={lb} (M^2-version {sq(L)}) s(L)={s_rec(L)} "
                  f"circ_LB={clog2(4*phi[L]/F(9,4))} C1={C1(L)}")
    print("L in [2,%d] with seg_LB < s(L):" % N, mism[:60], "count", len(mism))
