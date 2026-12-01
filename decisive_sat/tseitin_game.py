"""Graph-level analysis of Tseitin formulas.

For a connected graph ``G`` and the direct CNF encoding of ``T(G, charges)``,
unit propagation acts on a vertex constraint only when exactly one incident
edge is unassigned, and conflicts only when all are assigned with the wrong
parity.  Consequently (proved in the report, verified in the tests):

* every static strong UP-backdoor is a feedback edge set, so the minimum is
  the cyclomatic number ``|E| - |V| + 1``, for odd *and* even total charge;
* for odd total charge the minimum adaptive UP-decision depth equals the
  value of an *edge-deletion game*: the searcher deletes (queries) edges; when
  the robber's component splits, the robber (who controls parities) picks a
  side; the searcher wins once the robber's component is acyclic;
* without propagation the win condition becomes "the robber's component has
  no edges", which is the classical depth of resolution refutations of
  Tseitin formulas (decision trees for the falsified-clause search problem);
* for even total charge adaptivity does not help: depth equals the cyclomatic
  number, because the adversary can keep every component consistent.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from functools import lru_cache

import networkx as nx

from decisive_sat.cnf import iter_bits, popcount
from decisive_sat.measures import Budget, BudgetExceeded

LOGGER = logging.getLogger(__name__)


@dataclass
class EdgeGraph:
    """Graph with edges indexed ``0..m-1`` for bitmask manipulation."""

    edges: list[tuple]

    @staticmethod
    def from_graph(graph: nx.Graph) -> "EdgeGraph":
        """Index edges in the same order as :func:`decisive_sat.generators.tseitin`.

        Multigraphs are supported (parallel edges become distinct indices).
        """
        edges = sorted(tuple(sorted((u, v), key=repr)) for u, v in graph.edges())
        return EdgeGraph(edges)

    @property
    def full(self) -> int:
        """Mask containing every edge."""
        return (1 << len(self.edges)) - 1

    def components(self, mask: int) -> list[tuple[int, int]]:
        """Connected components of the edge set ``mask`` as ``(edge_mask, vertex_count)``."""
        parent: dict = {}

        def find(x):
            parent.setdefault(x, x)
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for index in iter_bits(mask):
            u, v = self.edges[index]
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
        groups: dict = {}
        vertex_counts: dict = {}
        for index in iter_bits(mask):
            root = find(self.edges[index][0])
            groups[root] = groups.get(root, 0) | (1 << index)
        for vertex in list(parent):
            root = find(vertex)
            vertex_counts[root] = vertex_counts.get(root, 0) + 1
        return [(edge_mask, vertex_counts[root]) for root, edge_mask in groups.items()]

    def is_acyclic_component(self, edge_mask: int, vertex_count: int) -> bool:
        """A connected edge set is acyclic iff it has ``vertex_count - 1`` edges."""
        return popcount(edge_mask) == vertex_count - 1


def game_value(graph: nx.Graph, leaf: str = "forest", budget: Budget | None = None) -> int:
    """Exact value of the edge-deletion robber game on a connected graph.

    Args:
        graph: connected graph.
        leaf: ``"forest"`` (unit propagation at the leaves) or ``"edgeless"``
            (no propagation: the robber must be isolated on a vertex).
        budget: node budget; raises :class:`BudgetExceeded` if exhausted.
    """
    if leaf not in ("forest", "edgeless"):
        raise ValueError("leaf must be 'forest' or 'edgeless'")
    if not nx.is_connected(graph):
        raise ValueError("graph must be connected")
    if graph.number_of_edges() == 0:
        return 0
    budget = budget or Budget(5_000_000)
    eg = EdgeGraph.from_graph(graph)

    def is_leaf(edge_mask: int, vertex_count: int) -> bool:
        if leaf == "forest":
            return eg.is_acyclic_component(edge_mask, vertex_count)
        return edge_mask == 0

    @lru_cache(maxsize=None)
    def value(edge_mask: int) -> int:
        budget.tick()
        best = popcount(edge_mask)
        for index in iter_bits(edge_mask):
            worst = 0
            for component, vertices in eg.components(edge_mask & ~(1 << index)):
                if not is_leaf(component, vertices):
                    worst = max(worst, value(component))
                    if 1 + worst >= best:
                        break
            best = min(best, 1 + worst)
            if best == 1:
                break
        return best

    components = eg.components(eg.full)
    if len(components) != 1:
        raise ValueError("graph must be connected")
    mask, vertices = components[0]
    if is_leaf(mask, vertices):
        return 0
    try:
        return value(mask)
    finally:
        value.cache_clear()


def two_core(edges: list[tuple], mask: int) -> int:
    """Edges of the 2-core: repeatedly delete edges at degree-1 vertices."""
    while True:
        degree: dict = {}
        for index in iter_bits(mask):
            u, v = edges[index]
            degree[u] = degree.get(u, 0) + 1
            degree[v] = degree.get(v, 0) + 1
        remove = 0
        for index in iter_bits(mask):
            u, v = edges[index]
            if degree[u] == 1 or degree[v] == 1:
                remove |= 1 << index
        if not remove:
            return mask
        mask &= ~remove


def chain_representatives(edges: list[tuple], mask: int) -> list[int]:
    """One edge per maximal chain of degree-2 vertices of a graph without leaves.

    Deleting any edge of a chain turns the rest of the chain into pendant
    paths, so all edges of a chain are equivalent moves in the forest game.
    """
    adjacency: dict = {}
    for index in iter_bits(mask):
        u, v = edges[index]
        adjacency.setdefault(u, []).append((index, v))
        adjacency.setdefault(v, []).append((index, u))
    seen = 0
    representatives = []
    for index in iter_bits(mask):
        if seen >> index & 1:
            continue
        chain = 1 << index
        frontier = list(edges[index])
        while frontier:
            vertex = frontier.pop()
            if len(adjacency[vertex]) != 2:
                continue
            for other_index, other in adjacency[vertex]:
                if not chain >> other_index & 1:
                    chain |= 1 << other_index
                    frontier.append(other)
        seen |= chain
        representatives.append(index)
    return representatives


def cyclomatic_lower_bound(cyclomatic: int) -> int:
    """Forest-game lower bound ``1 + ceil(log2 c)`` for cyclomatic number ``c >= 1``.

    A deletion either removes one cycle (non-bridge) or splits the component,
    and the robber keeps the half with at least ``ceil(c / 2)`` independent cycles.
    """
    if cyclomatic <= 0:
        return 0
    return 1 + (cyclomatic - 1).bit_length()


def forest_game_value(graph: nx.Graph, budget: Budget | None = None) -> int:
    """Fast exact forest-game value (adaptive UP depth of odd-charge Tseitin).

    Reductions: the value only depends on the 2-core of the robber's
    component; edges on a common chain are equivalent moves; and the
    cyclomatic lower bound prunes iterative deepening.
    """
    if not nx.is_connected(graph):
        raise ValueError("graph must be connected")
    if graph.number_of_edges() == 0:
        return 0
    budget = budget or Budget(5_000_000)
    eg = EdgeGraph.from_graph(graph)
    edges = eg.edges
    winnable: dict[int, int] = {}
    unwinnable: dict[int, int] = {}

    def cyclomatic(mask: int) -> int:
        vertices = set()
        for index in iter_bits(mask):
            vertices.update(edges[index])
        return popcount(mask) - len(vertices) + 1

    def can_win(mask: int, depth: int) -> bool:
        if winnable.get(mask, 1 << 30) <= depth:
            return True
        if unwinnable.get(mask, -1) >= depth:
            return False
        if cyclomatic_lower_bound(cyclomatic(mask)) > depth:
            unwinnable[mask] = max(unwinnable.get(mask, -1), depth)
            return False
        budget.tick()
        for index in chain_representatives(edges, mask):
            if all(
                can_win(core, depth - 1)
                for component, _ in eg.components(mask & ~(1 << index))
                if (core := two_core(edges, component))
            ):
                winnable[mask] = min(winnable.get(mask, 1 << 30), depth)
                return True
        unwinnable[mask] = max(unwinnable.get(mask, -1), depth)
        return False

    if len(eg.components(eg.full)) != 1:
        raise ValueError("graph must be connected")
    root = two_core(edges, eg.full)
    if root == 0:
        return 0
    depth = cyclomatic_lower_bound(cyclomatic(root))
    while not can_win(root, depth):
        depth += 1
    return depth


def forest_game_value_or_none(graph: nx.Graph, limit: int) -> int | None:
    """:func:`forest_game_value` returning ``None`` when the budget is exhausted."""
    try:
        return forest_game_value(graph, Budget(limit))
    except BudgetExceeded:
        return None


def bisection_strategy_depth(graph: nx.Graph, seed: int = 0) -> int:
    """Upper bound on the forest-game value from recursive Kernighan-Lin bisection.

    Strategy: in the robber's (cyclic) component, query every edge of a
    balanced bisection cut, then follow the robber into the worst resulting
    component.  The depth of this explicit strategy upper-bounds the adaptive
    UP-decision depth of the odd-charge Tseitin formula.
    """
    eg = EdgeGraph.from_graph(graph)
    if not eg.edges:
        return 0

    @lru_cache(maxsize=None)
    def depth(edge_mask: int) -> int:
        components = eg.components(edge_mask)
        (component, vertices), = components
        if eg.is_acyclic_component(component, vertices):
            return 0
        sub = nx.Graph()
        sub.add_edges_from(eg.edges[i] for i in iter_bits(component))
        left, _ = nx.algorithms.community.kernighan_lin_bisection(sub, seed=seed)
        cut = 0
        for i in iter_bits(component):
            u, v = eg.edges[i]
            if (u in left) != (v in left):
                cut |= 1 << i
        if cut == 0:
            cut = 1 << next(iter_bits(component))
        worst = 0
        for part, part_vertices in eg.components(component & ~cut):
            if not eg.is_acyclic_component(part, part_vertices):
                worst = max(worst, depth(part))
        return popcount(cut) + worst

    try:
        return depth(eg.full)
    finally:
        depth.cache_clear()


def ladder_strategy_depth(rungs: int) -> int:
    """Depth of the explicit binary-search strategy on the circular ladder.

    Cut the ring once (two edges), then repeatedly cut the robber's segment
    of ``L`` rungs in the middle (two edges); a segment of ``L`` rungs can also
    be finished by deleting its ``L - 1`` cycle-closing edges.
    """
    def segment(length: int) -> int:
        if length <= 1:
            return 0
        return min(length - 1, 2 + segment((length + 1) // 2))

    return min(rungs + 1, 2 + segment(rungs))


def cyclomatic_number(graph: nx.Graph) -> int:
    """|E| - |V| + (number of connected components)."""
    return graph.number_of_edges() - graph.number_of_nodes() + nx.number_connected_components(graph)


def game_value_or_none(graph: nx.Graph, leaf: str, limit: int) -> int | None:
    """:func:`game_value` returning ``None`` when the budget is exhausted."""
    try:
        return game_value(graph, leaf, Budget(limit))
    except BudgetExceeded:
        return None
