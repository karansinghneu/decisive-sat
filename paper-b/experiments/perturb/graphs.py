"""Small graph families the author used: cycles, paths, tadpoles (cycle+tail),
thetas, ladders/prisms, grids, K4, wheels, and small random cubic graphs.
All returned as engine.Graph; integer-labelled nodes.
"""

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
    """Cycle C_c with a pendant path of `tail_len` edges attached (lollipop)."""
    g = cycle(cycle_len)
    prev = 0
    for i in range(tail_len):
        new = cycle_len + i
        g.add_edge(prev, new)
        prev = new
    return g


def theta(a, b, c):
    """Theta graph: two hub vertices joined by 3 internally disjoint paths of
    a, b, c edges.  Cyclomatic number 2."""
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
    """Circular ladder CL_n = C_n x K2 (two n-cycles joined by n rungs)."""
    g = Graph()
    for i in range(n):
        g.add_edge(("a", i), ("a", (i + 1) % n))
        g.add_edge(("b", i), ("b", (i + 1) % n))
        g.add_edge(("a", i), ("b", i))
    return g


def ladder(n):
    """Path ladder P_n x K2 (two paths of n vertices + n rungs)."""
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
    """Wheel W_n: a cycle C_n plus a hub connected to all rim vertices."""
    g = cycle(n)
    hub = "hub"
    for i in range(n):
        g.add_edge(hub, i)
    return g


def bowtie():
    """Two triangles sharing a vertex."""
    g = Graph()
    for a, b in [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]:
        g.add_edge(a, b)
    return g


def random_cubic(n, seed):
    """A connected 3-regular (cubic) graph on n vertices (n even), simple."""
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
