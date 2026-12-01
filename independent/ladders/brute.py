#!/usr/bin/env python3
"""Literal brute force for g_forest, directly from the definition, on edge sets of the ORIGINAL
graph (no kernel, no canonical forms, no bounds).  Memo on frozenset of edge ids of a component.
Option prune_pendant=True removes pendant edges (an edge with an endpoint of degree 1 lies on no
cycle; deleting it never changes the cycle space of any component, and it never helps): used only
to reach slightly larger graphs; the pure version is used for the smaller checks."""
from functools import lru_cache


def make(edges, prune_pendant=False):
    edges = list(edges)

    def components(es):
        adj = {}
        for i in es:
            u, v = edges[i]
            adj.setdefault(u, []).append(i)
            adj.setdefault(v, []).append(i)
        seen = set()
        comps = []
        for s in adj:
            if s in seen:
                continue
            seen.add(s)
            q = [s]
            ce = set()
            nv = 1
            while q:
                x = q.pop()
                for i in adj[x]:
                    ce.add(i)
                    u, v = edges[i]
                    y = v if u == x else u
                    if y not in seen:
                        seen.add(y)
                        nv += 1
                        q.append(y)
            comps.append((nv, frozenset(ce)))
        return comps

    def prune(es):
        es = set(es)
        while True:
            deg = {}
            for i in es:
                u, v = edges[i]
                deg[u] = deg.get(u, 0) + 1
                deg[v] = deg.get(v, 0) + 1
            rm = {i for i in es if deg[edges[i][0]] == 1 or deg[edges[i][1]] == 1}
            if not rm:
                return frozenset(es)
            es -= rm

    @lru_cache(maxsize=None)
    def gc(es):  # es: edge set of a connected graph
        nv = len({x for i in es for x in edges[i]})
        if len(es) == nv - 1:
            return 0
        best = None
        for e in es:
            v = g(es - {e})
            if best is None or v < best:
                best = v
        return 1 + best

    def g(es):
        if prune_pendant:
            es = prune(es)
        return max((gc(ce) for nv, ce in components(es)), default=0)

    return lambda: g(frozenset(range(len(edges))))
