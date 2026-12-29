"""Small graph families: cycles, paths, tadpoles, thetas, ladders/prisms,
grids, complete graphs, wheels, bowtie, random cubic.  Pure Python.
Reimplemented standalone for this experiment."""

from __future__ import annotations

import random

from engine import Graph


def cycle(n):
    g = Graph()
    for i in range(n):
        g.add_edge(i, (i + 1) % n)
    return g


def path(n):
    g = Graph()
    for i in range(n - 1):
        g.add_edge(i, i + 1)
    return g


def tadpole(cycle_len, tail_len):
    g = cycle(cycle_len)
    prev = 0
    for i in range(tail_len):
        new = cycle_len + i
        g.add_edge(prev, new)
        prev = new
    return g


def theta(a, b, c):
    g = Graph()
    s, t = "S", "T"
    g.add_node(s)
    g.add_node(t)
    label = 0

    def add_path(length):
        nonlocal label
        prev = s
        for i in range(length - 1):
            node = ("p", label)
            label += 1
            g.add_edge(prev, node)
            prev = node
        g.add_edge(prev, t)

    for length in (a, b, c):
        add_path(length)
    return g


def prism(n):
    g = Graph()
    for i in range(n):
        g.add_edge(("a", i), ("a", (i + 1) % n))
        g.add_edge(("b", i), ("b", (i + 1) % n))
        g.add_edge(("a", i), ("b", i))
    return g


def ladder(n):
    g = Graph()
    for i in range(n):
        if i + 1 < n:
            g.add_edge(("a", i), ("a", i + 1))
            g.add_edge(("b", i), ("b", i + 1))
        g.add_edge(("a", i), ("b", i))
    return g


def grid(rows, cols):
    g = Graph()
    for r in range(rows):
        for c in range(cols):
            if c + 1 < cols:
                g.add_edge((r, c), (r, c + 1))
            if r + 1 < rows:
                g.add_edge((r, c), (r + 1, c))
    return g


def complete(n):
    g = Graph()
    for i in range(n):
        for j in range(i + 1, n):
            g.add_edge(i, j)
    return g


def wheel(n):
    g = cycle(n)
    hub = "hub"
    for i in range(n):
        g.add_edge(hub, i)
    return g


def bowtie():
    g = Graph()
    for a, b in [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]:
        g.add_edge(a, b)
    return g


def random_cubic(n, seed):
    rng = random.Random(seed)
    for _ in range(5000):
        stubs = []
        for v in range(n):
            stubs.extend([v, v, v])
        rng.shuffle(stubs)
        edges = set()
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or (min(u, v), max(u, v)) in edges:
                ok = False
                break
            edges.add((min(u, v), max(u, v)))
        if not ok:
            continue
        g = Graph()
        for v in range(n):
            g.add_node(v)
        for u, v in edges:
            g.add_edge(u, v)
        if all(g.degree(v) == 3 for v in g.nodes) and g.is_connected():
            return g
    raise RuntimeError(f"failed to sample connected cubic graph n={n}")


def theta_tail():
    g = theta(3, 3, 3)
    g.add_edge("S", ("tail", 0))
    g.add_edge(("tail", 0), ("tail", 1))
    return g


def prism_tails():
    g = prism(3)
    g.add_edge(("a", 0), ("t", 0))
    g.add_edge(("t", 0), ("t", 1))
    return g
