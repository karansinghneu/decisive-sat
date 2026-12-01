"""Exact graph parameters for comparing the Tseitin games with prior-art notions.

Everything here is exact; every search takes a :class:`~decisive_sat.measures.Budget`
and raises :class:`~decisive_sat.measures.BudgetExceeded` when it is exhausted
(callers record such values as missing, never estimate them).

Parameters implemented independently of :mod:`decisive_sat.tseitin_game`:

* :func:`edge_ranking_number` -- minimum height of an edge elimination tree
  (= treedepth of the line graph), via bitmask iterative deepening;
* :func:`elimination_distance_forest_edges` -- ``ed_F``: 0 on a forest, else
  ``1 + min_e max_C ed_F(C)`` over the components ``C`` of ``G - e``;
* :func:`treedepth` and :func:`vertex_elimination_distance_forest` (vertex versions);
* :func:`treewidth_exact`, :func:`pathwidth_exact` (subset dynamic programmes);
* :func:`edge_expansion_exact`, :func:`bisection_width_exact` (enumeration);
* :func:`connected_cubic_graphs` -- isomorph-free generation of connected
  cubic graphs by edge insertion from ``K4`` (checked against OEIS A002851).
"""

from __future__ import annotations

import itertools
import math

import networkx as nx
import numpy as np

from decisive_sat.measures import Budget, BudgetExceeded

INF = 1 << 30


def _bits(mask: int):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def ceil_log2(x: int) -> int:
    """``ceil(log2 x)`` for ``x >= 1``."""
    return (x - 1).bit_length()


# --------------------------------------------------------------------------- edge games


class LineMask:
    """Edges of a (multi)graph as bits; adjacency of the line graph as masks."""

    def __init__(self, edges: list[tuple]):
        self.edges = list(edges)
        vertices = sorted({x for e in self.edges for x in e}, key=repr)
        self.vindex = {x: i for i, x in enumerate(vertices)}
        self.evert = [(1 << self.vindex[u]) | (1 << self.vindex[v]) for u, v in self.edges]
        incident: dict[int, int] = {}
        for i, (u, v) in enumerate(self.edges):
            for x in (u, v):
                incident[self.vindex[x]] = incident.get(self.vindex[x], 0) | (1 << i)
        self.incident = incident
        self.ladj = []
        for i, (u, v) in enumerate(self.edges):
            self.ladj.append((incident[self.vindex[u]] | incident[self.vindex[v]]) & ~(1 << i))

    @staticmethod
    def from_graph(graph: nx.Graph) -> "LineMask":
        return LineMask(sorted(tuple(sorted((u, v), key=repr)) for u, v in graph.edges()))

    @property
    def full(self) -> int:
        return (1 << len(self.edges)) - 1

    def components(self, mask: int) -> list[int]:
        """Edge masks of the connected components of the edge set ``mask``."""
        out = []
        while mask:
            comp = mask & -mask
            frontier = comp
            while frontier:
                reach = 0
                for i in _bits(frontier):
                    reach |= self.ladj[i]
                frontier = reach & mask & ~comp
                comp |= frontier
            out.append(comp)
            mask &= ~comp
        return out

    def vertex_count(self, mask: int) -> int:
        vm = 0
        for i in _bits(mask):
            vm |= self.evert[i]
        return vm.bit_count()

    def cyclomatic(self, comp: int) -> int:
        """Cyclomatic number of a *connected* edge set."""
        return comp.bit_count() - self.vertex_count(comp) + 1

    def max_degree(self, mask: int) -> int:
        return max((( inc & mask).bit_count() for inc in self.incident.values()), default=0)


def _edge_game(graph_or_lm, leaf: str, budget: Budget | None) -> int:
    """Iterative-deepening solver for ``1 + min_e max_C value(C)`` with leaf test."""
    lm = graph_or_lm if isinstance(graph_or_lm, LineMask) else LineMask.from_graph(graph_or_lm)
    budget = budget or Budget(10_000_000)
    yes: dict[int, int] = {}
    no: dict[int, int] = {}

    def is_leaf(comp: int) -> bool:
        if leaf == "edgeless":
            return comp == 0
        c = lm.cyclomatic(comp)
        if leaf == "line_forest":
            return c == 0 or (c == 1 and comp.bit_count() == 3)
        return c == 0

    def lower(comp: int) -> int:
        c = lm.cyclomatic(comp)
        lb = 1 + ceil_log2(c) if c >= 1 else 0
        if leaf == "line_forest":
            lb = ceil_log2(c) if c >= 2 else 0
        if leaf == "edgeless":
            # a connected edge set of height h has at most 2^h - 1 edges; a
            # star of degree d is a subgraph (line graph contains K_d).
            lb = max(lb, ceil_log2(comp.bit_count() + 1), lm.max_degree(comp))
        return lb

    def win(comp: int, depth: int) -> bool:
        if yes.get(comp, INF) <= depth:
            return True
        if no.get(comp, -1) >= depth:
            return False
        if depth <= 0 or lower(comp) > depth:
            no[comp] = depth
            return False
        budget.tick()
        for i in _bits(comp):
            rest = comp & ~(1 << i)
            if all(win(c, depth - 1) for c in lm.components(rest) if not is_leaf(c)):
                yes[comp] = min(yes.get(comp, INF), depth)
                return True
        no[comp] = max(no.get(comp, -1), depth)
        return False

    best = 0
    for comp in lm.components(lm.full):
        if is_leaf(comp):
            continue
        depth = max(lower(comp), best)
        while not win(comp, depth):
            depth += 1
        best = max(best, depth)
    return best


def edge_ranking_number(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Edge-ranking number chi'_r(G): 0 without edges, else 1 + min_e max_C chi'_r(C)."""
    return _edge_game(graph, "edgeless", budget)


def elimination_distance_forest_edges(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Edge elimination distance to a forest (definition in the module docstring)."""
    return _edge_game(graph, "forest", budget)


def elimination_distance_line_forests(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Bulian-Dawar elimination distance of L(G) to {L(F): F forest} (claw-free block graphs).

    Same recursion as ``ed_F`` on edge sets; the base case also accepts a
    triangle component because L(K3) = K3 = L(K_{1,3}) (Whitney).
    """
    return _edge_game(graph, "line_forest", budget)


def edge_ranking_reference(graph: nx.Graph) -> int:
    """Literal memoised recursion of the edge-ranking definition (tiny graphs only)."""
    lm = LineMask.from_graph(graph)
    memo: dict[int, int] = {}

    def rank(comp: int) -> int:
        if comp in memo:
            return memo[comp]
        best = INF
        for i in _bits(comp):
            best = min(best, 1 + max((rank(c) for c in lm.components(comp & ~(1 << i))), default=0))
        memo[comp] = best
        return best

    return max((rank(c) for c in lm.components(lm.full)), default=0)


def block_deletion_depth(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Deletion depth of the cycle matroid down to a free matroid.

    Like ``ed_F`` but the "robber" may choose any 2-connected block (matroid
    component) instead of a graph component: 0 if acyclic, else
    ``max_B 1 + min_{e in B} value(B - e)`` over the cyclic blocks ``B``.
    """
    lm = LineMask.from_graph(graph)
    budget = budget or Budget(10_000_000)
    memo: dict[int, int] = {}

    def blocks(mask: int) -> list[int]:
        sub = nx.Graph()
        sub.add_edges_from((lm.edges[i][0], lm.edges[i][1], {"i": i}) for i in _bits(mask))
        out = []
        for block in nx.biconnected_component_edges(sub):
            if len(block) > 1:
                out.append(sum(1 << sub.edges[e]["i"] for e in block))
        return out

    def value(block: int) -> int:
        if block in memo:
            return memo[block]
        budget.tick()
        best = INF
        for i in _bits(block):
            best = min(best, 1 + max((value(b) for b in blocks(block & ~(1 << i))), default=0))
            if best == 1:
                break
        memo[block] = best
        return best

    return max((value(b) for b in blocks(lm.full)), default=0)


# ----------------------------------------------------------------- vertex parameters


class VertexMask:
    def __init__(self, graph: nx.Graph):
        self.nodes = sorted(graph.nodes, key=repr)
        index = {x: i for i, x in enumerate(self.nodes)}
        self.n = len(self.nodes)
        self.adj = [0] * self.n
        for u, v in graph.edges():
            if u != v:
                self.adj[index[u]] |= 1 << index[v]
                self.adj[index[v]] |= 1 << index[u]

    @property
    def full(self) -> int:
        return (1 << self.n) - 1

    def components(self, mask: int) -> list[int]:
        out = []
        while mask:
            comp = mask & -mask
            frontier = comp
            while frontier:
                reach = 0
                for i in _bits(frontier):
                    reach |= self.adj[i]
                frontier = reach & mask & ~comp
                comp |= frontier
            out.append(comp)
            mask &= ~comp
        return out

    def edge_count(self, mask: int) -> int:
        return sum((self.adj[i] & mask).bit_count() for i in _bits(mask)) // 2


def _vertex_game(graph: nx.Graph, leaf: str, budget: Budget | None) -> int:
    vm = VertexMask(graph)
    budget = budget or Budget(10_000_000)
    memo: dict[int, int] = {}

    def is_leaf(comp: int) -> bool:
        if leaf == "empty":
            return comp == 0
        return vm.edge_count(comp) == comp.bit_count() - 1

    def value(comp: int) -> int:
        if comp in memo:
            return memo[comp]
        budget.tick()
        best = comp.bit_count()
        for i in _bits(comp):
            worst = 0
            for c in vm.components(comp & ~(1 << i)):
                if not is_leaf(c):
                    worst = max(worst, value(c))
                    if 1 + worst >= best:
                        break
            best = min(best, 1 + worst)
            if best == 1:
                break
        memo[comp] = best
        return best

    return max((value(c) for c in vm.components(vm.full) if not is_leaf(c)), default=0)


def treedepth(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Vertex treedepth (1 for a single vertex)."""
    return _vertex_game(graph, "empty", budget)


def vertex_elimination_distance_forest(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Elimination distance to a forest in the vertex sense (Bulian-Dawar)."""
    return _vertex_game(graph, "forest", budget)


def _threshold_order_search(vm: VertexMask, k: int, cost, budget: Budget) -> bool:
    """Is there a vertex order whose every step costs <= k?  (layered subset search)."""
    layer = {0}
    for _ in range(vm.n):
        nxt = set()
        for s in layer:
            for v in _bits(vm.full & ~s):
                budget.tick()
                if cost(s, v) <= k:
                    nxt.add(s | (1 << v))
        if not nxt:
            return False
        layer = nxt
    return True


def treewidth_exact(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Exact treewidth by the elimination-order subset search of Bodlaender et al."""
    vm = VertexMask(graph)
    if graph.number_of_edges() == 0:
        return 0
    budget = budget or Budget(20_000_000)

    def q(s: int, v: int) -> int:
        comp = 1 << v
        frontier = comp
        border = 0
        while frontier:
            reach = 0
            for i in _bits(frontier):
                reach |= vm.adj[i]
            border |= reach & ~s
            frontier = reach & s & ~comp
            comp |= frontier
        return (border & ~(1 << v)).bit_count()

    lb = max(nx.core_number(graph).values())
    ub = min(
        nx.algorithms.approximation.treewidth_min_degree(graph)[0],
        nx.algorithms.approximation.treewidth_min_fill_in(graph)[0],
    )
    for k in range(lb, ub):
        if _threshold_order_search(vm, k, q, budget):
            return k
    return ub


def pathwidth_exact(graph: nx.Graph, lower: int = 0, budget: Budget | None = None) -> int:
    """Exact pathwidth (= vertex separation number) by subset search."""
    vm = VertexMask(graph)
    if graph.number_of_edges() == 0:
        return 0
    budget = budget or Budget(20_000_000)

    def cost(s: int, v: int) -> int:
        t = s | (1 << v)
        return sum(1 for i in _bits(t) if vm.adj[i] & ~t)

    k = max(lower, 1)
    while not _threshold_order_search(vm, k, cost, budget):
        k += 1
    return k


# ------------------------------------------------------------- cut parameters


def _cut_table(graph: nx.Graph):
    nodes = sorted(graph.nodes, key=repr)
    index = {x: i for i, x in enumerate(nodes)}
    n = len(nodes)
    masks = np.arange(1 << (n - 1), dtype=np.int64)  # vertex n-1 always outside S
    cut = np.zeros(masks.shape, dtype=np.int64)
    for u, v in graph.edges():
        cut += ((masks >> index[u]) ^ (masks >> index[v])) & 1
    size = np.zeros(masks.shape, dtype=np.int64)
    for i in range(n - 1):
        size += (masks >> i) & 1
    return n, cut, size


def edge_expansion_exact(graph: nx.Graph, max_vertices: int = 22) -> float | None:
    """min over 1 <= |S| <= n/2 of |cut(S)| / |S|; ``None`` if n > max_vertices."""
    if graph.number_of_nodes() > max_vertices or graph.number_of_nodes() < 2:
        return None
    n, cut, size = _cut_table(graph)
    small = np.minimum(size, n - size)
    ok = small > 0
    return float(np.min(cut[ok] / small[ok]))


def bisection_width_exact(graph: nx.Graph, max_vertices: int = 22) -> int | None:
    """min |cut(S)| over |S| = floor(n/2); ``None`` if n > max_vertices."""
    if graph.number_of_nodes() > max_vertices or graph.number_of_nodes() < 2:
        return None
    n, cut, size = _cut_table(graph)
    ok = (size == n // 2) | (size == n - n // 2)
    return int(np.min(cut[ok]))


# --------------------------------------------------------------- derived graphs


def two_core_graph(graph: nx.Graph) -> nx.Graph:
    core = nx.k_core(graph, 2) if graph.number_of_edges() else nx.Graph()
    return nx.Graph(core)


def cotree_edge_ranks(graph: nx.Graph, cap: int = 300, budget_each: int = 200_000):
    """(min, max, exhaustive) of chi'_r(G - E(T)) over spanning trees T (first ``cap``)."""
    values = []
    exhaustive = True
    for count, tree in enumerate(nx.SpanningTreeIterator(graph)):
        if count >= cap:
            exhaustive = False
            break
        rest = nx.Graph()
        rest.add_edges_from(e for e in graph.edges() if not tree.has_edge(*e))
        values.append(edge_ranking_number(rest, Budget(budget_each)) if rest.number_of_edges() else 0)
    return min(values), max(values), exhaustive


# ----------------------------------------------------------- cubic generation


def _invariant(graph) -> tuple:
    nodes = sorted(graph)
    matrix = np.zeros((len(nodes), len(nodes)))
    index = {x: i for i, x in enumerate(nodes)}
    for u, v in graph.edges():
        matrix[index[u], index[v]] += 1
        matrix[index[v], index[u]] += 1
    return tuple(np.round(np.linalg.eigvalsh(matrix), 5)) + tuple(np.round(np.linalg.eigvalsh(matrix @ matrix @ matrix).tolist(), 3))


def _dedup(graphs):
    buckets: dict = {}
    out = []
    for g in graphs:
        bucket = buckets.setdefault(_invariant(g), [])
        if any(nx.is_isomorphic(g, h) for h in bucket):
            continue
        bucket.append(g)
        out.append(g)
    return out


def _parallel_pairs(g: nx.MultiGraph) -> int:
    return sum(1 for u, v in set(tuple(sorted(e)) for e in g.edges()) if u == v or g.number_of_edges(u, v) > 1)


def _excess(g: nx.MultiGraph) -> int:
    """Sum over vertex pairs of (multiplicity - 1)."""
    pairs = set(tuple(sorted(e)) for e in g.edges())
    return sum(g.number_of_edges(u, v) - (u != v) for u, v in pairs)


PRUNE = True


def connected_cubic_graphs(max_vertices: int) -> dict[int, list[nx.Graph]]:
    """Connected simple cubic graphs up to isomorphism for 4 <= n <= max_vertices.

    Works with cubic multigraphs (loops allowed): start from the two cubic
    multigraphs on two vertices (theta and dumbbell) and apply edge insertion (subdivide
    two edges, possibly the same one twice, and join the two new vertices)
    vertex-to-triangle expansion and bridge joins of two smaller multigraphs,
    rejecting isomorphs at every size.  Multigraphs with more parallel pairs
    than the remaining insertions can remove are pruned.  Completeness is
    checked against OEIS A002851 (1, 2, 5, 19, 85, 509, 4060) by the caller.
    """
    theta = nx.MultiGraph()
    theta.add_edges_from([(0, 1)] * 3)
    dumbbell = nx.MultiGraph()
    dumbbell.add_edges_from([(0, 0), (0, 1), (1, 1)])
    level = [theta, dumbbell]
    levels = {2: level}
    simple: dict[int, list[nx.Graph]] = {}
    n = 2
    while n + 2 <= max_vertices:
        remaining = (max_vertices - n - 2) // 2
        candidates = []
        for g in level:
            edges = list(g.edges(keys=True))
            for i, j in itertools.combinations_with_replacement(range(len(edges)), 2):
                h = nx.MultiGraph(g)
                x, y = n, n + 1
                a, b, ka = edges[i]
                c, d, kc = edges[j]
                if i == j:
                    h.remove_edge(a, b, key=ka)
                    h.add_edges_from([(a, x), (x, y), (y, b), (x, y)])
                else:
                    h.remove_edge(a, b, key=ka)
                    h.remove_edge(c, d, key=kc)
                    h.add_edges_from([(a, x), (x, b), (c, y), (y, d), (x, y)])
                if PRUNE is False or _excess(h) <= 2 * remaining:
                    candidates.append(h)
            for vertex in list(g.nodes):
                # vertex-to-triangle expansion (also adds two vertices)
                incident = list(g.edges(vertex, keys=True))
                if any(u == w for u, w, _ in incident):
                    continue
                h = nx.MultiGraph(g)
                x, y = n, n + 1
                h.remove_edges_from(incident)
                ends = [w for _, w, _ in incident]
                h.add_edges_from([(vertex, ends[0]), (x, ends[1]), (y, ends[2]), (vertex, x), (x, y), (y, vertex)])
                if PRUNE is False or _excess(h) <= 2 * remaining:
                    candidates.append(h)
        # bridge join: subdivide an edge in each of two smaller multigraphs and
        # join the two subdivision vertices (inverse of deleting a bridge)
        for n1 in range(2, n // 2 + 1, 2):
            n2 = n - n1
            for ga in levels[n1]:
                for gb in levels[n2]:
                    if n1 == n2 and id(ga) > id(gb):
                        continue
                    base = nx.disjoint_union(ga, gb)
                    shift = n1
                    for a, b, ka in ga.edges(keys=True):
                        for c, d, kc in gb.edges(keys=True):
                            h = nx.MultiGraph(base)
                            x, y = n, n + 1
                            h.remove_edge(a, b, key=ka)
                            h.remove_edge(c + shift, d + shift, key=kc)
                            h.add_edges_from([(a, x), (x, b), (c + shift, y), (y, d + shift), (x, y)])
                            if PRUNE is False or _excess(h) <= 2 * remaining:
                                candidates.append(h)
        level = _dedup(candidates)
        n += 2
        levels[n] = level
        simple[n] = [nx.Graph(g) for g in level if _parallel_pairs(g) == 0]
    return simple


A002851 = {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509, 16: 4060, 18: 41301}


# -------------------------------------------------------------------- C1


def ladder_c1(k: int) -> int:
    """Conjecture C1: min(k + 1, 2 + s(k)), s(1) = 0, s(L) = min(L - 1, 2 + s(ceil(L/2)))."""
    def s(length: int) -> int:
        if length <= 1:
            return 0
        return min(length - 1, 2 + s(math.ceil(length / 2)))

    return min(k + 1, 2 + s(k))


def exact_or_none(function, *args, **kwargs):
    """Call ``function``; return ``None`` on :class:`BudgetExceeded`."""
    try:
        return function(*args, **kwargs)
    except BudgetExceeded:
        return None
