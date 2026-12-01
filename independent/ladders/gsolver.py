#!/usr/bin/env python3
"""Fresh exact solver for the edge-deletion forest game g_forest (shares no code with decisive_sat/).

g(G) = max over components C of g(C); g(C) = 0 if C is a tree, else 1 + min_e g(C - e).

Method
------
* Work on the *kernel* multigraph: 2-core with degree-2 vertices suppressed (loops and parallel
  edges kept).  Deleting any edge of a suppressed path is the same move as deleting the kernel edge.
* Iterative deepening on the predicate win(G, d) := [g(G) <= d], with a transposition table keyed by
  an exact canonical form of the kernel multigraph (nauty canonical labelling of the vertex/edge
  incidence graph, via pynauty; the key is the sorted canonically relabelled edge multiset, which
  determines the multigraph up to isomorphism exactly - no hashing).
* Bounds used for pruning (both proved; REPORT.md Theorem 4.4(5), and README.md in this folder):
      1 + ceil(log2 c) <= g(C) <= c      for connected C with cyclomatic number c >= 1.
  No ladder-specific bound is used, so the ladder values are independent of Theorem C1.
* Moves are restricted to one representative per Aut(kernel)-orbit of kernel edges (nauty orbits).
* Optional extra lower bounds may be supplied by the caller (lb_hook) - only used if proven.
"""
import sys
from math import ceil, log2
import pynauty

sys.setrecursionlimit(10000)


def LB(c):
    return 0 if c == 0 else 1 + (c - 1).bit_length()  # 1 + ceil(log2 c)


def kernel_components(n, edges):
    """edges: list of (u,v) on vertices 0..n-1 (multigraph, loops allowed).
    Returns list of connected kernels (nk, edge list) with cyclomatic number >= 1."""
    # adjacency: vertex -> dict edge_id -> other endpoint
    inc = [dict() for _ in range(n)]
    E = {}
    for i, (u, v) in enumerate(edges):
        E[i] = (u, v)
        inc[u][i] = v
        inc[v][i] = u  # for loop u==v this is one entry; degree computed separately

    def deg(x):
        d = 0
        for i in inc[x]:
            a, b = E[i]
            d += 2 if a == b else 1
        return d

    # peel degree <= 1
    alive = [True] * n
    stack = [x for x in range(n) if deg(x) <= 1]
    while stack:
        x = stack.pop()
        if not alive[x]:
            continue
        if deg(x) > 1:
            continue
        alive[x] = False
        for i, y in list(inc[x].items()):
            del inc[x][i]
            if y != x:
                del inc[y][i]
                if alive[y] and deg(y) <= 1:
                    stack.append(y)
            del E[i]
    # suppress degree-2 vertices (not carrying a loop)
    nid = max(E.keys(), default=-1) + 1
    changed = True
    for x in range(n):
        if not alive[x]:
            continue
        if len(inc[x]) == 2 and deg(x) == 2:
            (i1, a), (i2, b) = list(inc[x].items())
            # remove x
            del inc[a][i1]
            del inc[b][i2]
            del E[i1]
            del E[i2]
            inc[x] = {}
            alive[x] = False
            E[nid] = (a, b)
            inc[a][nid] = b
            inc[b][nid] = a
            nid += 1
    # components
    comp = [-1] * n
    out = []
    for s in range(n):
        if not alive[s] or comp[s] >= 0:
            continue
        verts = [s]
        comp[s] = s
        q = [s]
        while q:
            x = q.pop()
            for y in inc[x].values():
                if comp[y] < 0:
                    comp[y] = s
                    verts.append(y)
                    q.append(y)
        idx = {v: j for j, v in enumerate(verts)}
        es = set()
        for v in verts:
            es.update(inc[v].keys())
        el = [(idx[E[i][0]], idx[E[i][1]]) for i in es]
        c = len(el) - len(verts) + 1
        if c >= 1:
            out.append((len(verts), el))
    return out


def canon(n, edges, want_orbits=False):
    m = len(edges)
    adj = {v: [] for v in range(n + m)}
    for j, (u, v) in enumerate(edges):
        adj[n + j].append(u)
        if v != u:
            adj[n + j].append(v)
    g = pynauty.Graph(n + m, directed=False, adjacency_dict=adj,
                      vertex_coloring=[set(range(n)), set(range(n, n + m))])
    lab = pynauty.canon_label(g)  # lab[i] = original vertex at canonical position i
    pos = [0] * (n + m)
    for i, x in enumerate(lab):
        pos[x] = i
    key = []
    for (u, v) in edges:
        a, b = pos[u], pos[v]
        key.append((a, b) if a <= b else (b, a))
    key.sort()
    keyb = (n, tuple(key))
    if not want_orbits:
        return keyb, None
    orbits = pynauty.autgrp(g)[3]
    reps = sorted({orbits[n + j] - n for j in range(m)})
    return keyb, reps


class Solver:
    def __init__(self, lb_hook=None):
        self.memo = {}   # key -> [lb, ub]
        self.nodes = 0
        self.lb_hook = lb_hook

    def win(self, n, edges, d):
        c = len(edges) - n + 1
        if c <= d:
            return True
        lbc = LB(c)
        if d < lbc:
            return False
        key, _ = canon(n, edges)
        ent = self.memo.get(key)
        if ent is None:
            lb0 = lbc
            if self.lb_hook is not None:
                lb0 = max(lb0, self.lb_hook(n, edges, c))
            ent = [lb0, c]
            self.memo[key] = ent
        if d >= ent[1]:
            return True
        if d < ent[0]:
            return False
        self.nodes += 1
        _, reps = canon(n, edges, want_orbits=True)
        kids = []
        for e in reps:
            rest = edges[:e] + edges[e + 1:]
            comps = kernel_components(n, rest)
            cs = [len(el) - nk + 1 for nk, el in comps]
            if any(LB(x) > d - 1 for x in cs):
                continue
            comps = sorted(comps, key=lambda t: -(len(t[1]) - t[0]))
            kids.append((max(cs, default=0), sum(cs), comps))
        kids.sort(key=lambda t: (t[0], t[1]))
        for _, _, comps in kids:
            if all(self.win(nk, el, d - 1) for nk, el in comps):
                ent[1] = d
                return True
        ent[0] = d + 1
        return False

    def value(self, n, edges, start=None):
        comps = kernel_components(n, edges)
        best = 0
        for nk, el in comps:
            c = len(el) - nk + 1
            d = max(LB(c), best if start is None else max(best, start))
            while not self.win(nk, el, d):
                d += 1
            best = max(best, d)
        return best

    def best_moves(self, n, edges, g):
        """Return edges (indices into kernel) achieving g-1 at the root (requires value computed)."""
        comps = kernel_components(n, edges)
        assert len(comps) == 1
        nk, el = comps[0]
        _, reps = canon(nk, el, want_orbits=True)
        good = []
        for e in reps:
            rest = el[:e] + el[e + 1:]
            cc = kernel_components(nk, rest)
            if all(self.win(a, b, g - 1) for a, b in cc):
                good.append((el[e], [len(b) - a + 1 for a, b in cc]))
        return nk, el, good


def circular_ladder(k):
    """vertices u_i = i, v_i = k+i; rungs, top rim, bottom rim. k>=3 is simple; k=1,2 multigraphs."""
    E = []
    for i in range(k):
        E.append((i, k + i))
    for i in range(k):
        E.append((i, (i + 1) % k))
    for i in range(k):
        E.append((k + i, k + (i + 1) % k))
    return 2 * k, E


def ladder_segment(L):
    E = [(i, L + i) for i in range(L)]
    E += [(i, i + 1) for i in range(L - 1)]
    E += [(L + i, L + i + 1) for i in range(L - 1)]
    return 2 * L, E


def s_rec(L, _m={}):
    if L == 1:
        return 0
    if L not in _m:
        _m[L] = min(L - 1, 2 + s_rec((L + 1) // 2))
    return _m[L]


def C1(k):
    return min(k + 1, 2 + s_rec(k))
