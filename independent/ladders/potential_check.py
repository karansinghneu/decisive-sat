#!/usr/bin/env python3
"""Machine check of the ingredients of the potential proof (REPORT.md section 6, Theorem C1).
(This is a sanity check of the hand proof, not a substitute for it.)

For H a subgraph of the circular ladder C_k x K2 (vertices u_i=i, v_i=k+i; rung i, top gap i =
u_i u_{i+1}, bottom gap i = v_i v_{i+1}):
  F(H) = sum over 2-edge-connected components B with a cycle of w(B), where
   * B misses some gap entirely ("open block"):   w = f(M), M = #rungs of B   [assert c(B) = M-1]
   * B has both rim edges at every gap ("full"):    w = 4 f(R), R = #rungs     [assert c(B) = R+1, R>=2]
   * otherwise ("ring"): arcs between single-edge gaps, M_s = #rungs of B in arc s,
         w = 2 * sum_{M_s>=2} f(M_s)  if some M_s >= 2, else 2           [assert c(B)=1+sum(M_s-1)]
  f(1)=0, f(L)=2^{j+2}(L-2^{j+1}) for 3*2^j <= L < 3*2^{j+1} (j>=-1)  (f(2)=2,f(3)=4,f(4)=8,...)
Checks:
  (A) exhaustive over all subgraphs of C_k x K2 for small k, random for larger k:
      halving lemma: for each connected component H with F(H) >= 4 and every edge e of H,
      some component H' of H-e has F(H') >= F(H)/2;   and F(H) in {0} U {2} U [4,inf).
  (B) random subgraphs: exact g (gsolver) >= ceil(log2 F) for every component with a cycle.
"""
import sys, random, itertools
from gsolver import Solver


def f(L):
    if L <= 1:
        return 0
    j = -1
    while 3 * 2 ** (j + 1) <= L:
        j += 1
    return int(2 ** (j + 2) * (L - 2 ** (j + 1)))


def ladder_edges(k):
    E = []
    for i in range(k):
        E.append(('r', i, (i, k + i)))
    for i in range(k):
        E.append(('t', i, (i, (i + 1) % k)))
    for i in range(k):
        E.append(('b', i, (k + i, k + (i + 1) % k)))
    return E


def components(es, E):
    adj = {}
    for i in es:
        u, v = E[i][2]
        adj.setdefault(u, []).append(i)
        adj.setdefault(v, []).append(i)
    seen = set(); out = []
    for s in adj:
        if s in seen:
            continue
        seen.add(s); q = [s]; ce = set(); vs = {s}
        while q:
            x = q.pop()
            for i in adj[x]:
                ce.add(i)
                u, v = E[i][2]
                y = v if u == x else u
                if y not in seen:
                    seen.add(y); vs.add(y); q.append(y)
        out.append((frozenset(ce), vs))
    return out


def is_bridge(es, e, E):
    u, v = E[e][2]
    rest = es - {e}
    adj = {}
    for i in rest:
        a, b = E[i][2]
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    seen = {u}; q = [u]
    while q:
        x = q.pop()
        for y in adj.get(x, []):
            if y not in seen:
                seen.add(y); q.append(y)
    return v not in seen


def F(es, E, k):
    es = frozenset(es)
    nonbr = frozenset(e for e in es if not is_bridge(es, e, E))
    total = 0
    for B, vs in components(nonbr, E):
        c = len(B) - len(vs) + 1
        if c == 0:
            continue
        gapcnt = [0] * k
        rungs = []
        for i in B:
            t, idx, _ = E[i]
            if t == 'r':
                rungs.append(idx)
            else:
                gapcnt[idx] += 1
        if 0 in gapcnt:
            M = len(rungs)
            assert c == M - 1, ("open", B)
            total += f(M)
        elif all(x == 2 for x in gapcnt):
            R = len(rungs)
            assert c == R + 1 and R >= 2, ("full", B)
            total += 4 * f(R)
        else:
            Z = [g for g in range(k) if gapcnt[g] == 1]
            rs = set(rungs)
            Ms = []
            for a, b in zip(Z, Z[1:] + [Z[0] + k]):
                # arc = columns a+1 .. b (mod k)
                Ms.append(sum(1 for col in range(a + 1, b + 1) if col % k in rs))
            assert c == 1 + sum(m - 1 for m in Ms if m >= 2), ("ring", B, Ms)
            w = 2 * sum(f(m) for m in Ms if m >= 2)
            total += w if w > 0 else 2
    return total


def check_halving(k, es, E):
    bad = 0
    for ce, vs in components(es, E):
        FH = F(ce, E, k)
        assert FH == 0 or FH == 2 or FH >= 4, FH
        if FH < 4:
            continue
        for e in ce:
            best = max((F(c2, E, k) for c2, _ in components(ce - {e}, E)), default=0)
            if 2 * best < FH:
                bad += 1
                print("HALVING FAILS", k, sorted(ce), e, FH, best)
    return bad


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "exhaustive":
        k = int(sys.argv[2])
        E = ladder_edges(k)
        m = len(E); bad = 0; cnt = 0
        for mask in range(1 << m):
            es = frozenset(i for i in range(m) if mask >> i & 1)
            bad += check_halving(k, es, E); cnt += 1
        print(f"exhaustive k={k}: {cnt} subgraphs, halving failures={bad}", flush=True)
    elif mode == "random":
        k, trials, p = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        rng = random.Random(k * 1000 + trials)
        E = ladder_edges(k); bad = 0
        for _ in range(trials):
            es = frozenset(i for i in range(len(E)) if rng.random() < p)
            bad += check_halving(k, es, E)
        print(f"random k={k} trials={trials} p={p}: halving failures={bad}", flush=True)
    elif mode == "gbound":
        k, trials, p = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        rng = random.Random(7 * k + trials)
        E = ladder_edges(k); S = Solver(); bad = 0; tight = 0; tot = 0
        for _ in range(trials):
            es = frozenset(i for i in range(len(E)) if rng.random() < p)
            for ce, vs in components(es, E):
                FH = F(ce, E, k)
                if FH == 0:
                    continue
                idx = {v: j for j, v in enumerate(sorted(vs))}
                g = S.value(len(vs), [(idx[E[i][2][0]], idx[E[i][2][1]]) for i in ce])
                lb = (FH - 1).bit_length()  # ceil(log2 FH) for integer FH>=1
                tot += 1
                if g < lb:
                    bad += 1; print("BOUND FAILS", k, sorted(ce), g, FH)
                tight += (g == lb)
        print(f"gbound k={k} components={tot} violations={bad} tight={tight}", flush=True)
