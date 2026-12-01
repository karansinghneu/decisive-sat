#!/usr/bin/env python3
"""Second, structurally different exact solver used only for cross-checking gsolver.py.
No kernel suppression, no nauty, no symmetry: states are frozensets of ORIGINAL edge ids of a
connected 2-core component (pendant edges stripped); moves are all edges of the state;
iterative deepening on 'g <= d' with the proved bounds 1+ceil(log2 c) <= g <= c."""
import sys
from gsolver import LB, circular_ladder, ladder_segment, C1, s_rec


class Plain:
    def __init__(self, edges):
        self.E = edges
        self.memo = {}

    def comps2core(self, es):
        E = self.E
        es = set(es)
        while True:
            deg = {}
            for i in es:
                u, v = E[i]
                deg[u] = deg.get(u, 0) + 1
                deg[v] = deg.get(v, 0) + 1
            rm = {i for i in es if deg[E[i][0]] == 1 or deg[E[i][1]] == 1}
            if not rm:
                break
            es -= rm
        adj = {}
        for i in es:
            u, v = E[i]
            adj.setdefault(u, []).append(i)
            adj.setdefault(v, []).append(i)
        seen = set(); out = []
        for s in adj:
            if s in seen:
                continue
            seen.add(s); q = [s]; ce = set(); nv = 1
            while q:
                x = q.pop()
                for i in adj[x]:
                    ce.add(i)
                    u, v = E[i]
                    y = v if u == x else u
                    if y not in seen:
                        seen.add(y); nv += 1; q.append(y)
            out.append((frozenset(ce), len(ce) - nv + 1))
        return out

    def win(self, es, c, d):
        if c <= d:
            return True
        if d < LB(c):
            return False
        ent = self.memo.setdefault(es, [LB(c), c])
        if d >= ent[1]:
            return True
        if d < ent[0]:
            return False
        for e in es:
            if all(self.win(ce, cc, d - 1) for ce, cc in self.comps2core(es - {e})):
                ent[1] = d
                return True
        ent[0] = d + 1
        return False

    def value(self):
        best = 0
        for ce, cc in self.comps2core(range(len(self.E))):
            d = LB(cc)
            while not self.win(ce, cc, d):
                d += 1
            best = max(best, d)
        return best


if __name__ == "__main__":
    import time
    kind, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for k in range(a, b + 1):
        n, E = circular_ladder(k) if kind == "circ" else ladder_segment(k)
        t = time.time()
        v = Plain(E).value()
        pred = C1(k) if kind == "circ" else s_rec(k)
        print(f"plain {kind} k={k} value={v} pred={pred} time={time.time()-t:.1f}s", flush=True)
