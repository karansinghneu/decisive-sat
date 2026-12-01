"""Tests for decisive_sat.prior_art (edge ranking, elimination distances, widths, cubic generation)."""

from __future__ import annotations

import random

import networkx as nx

from decisive_sat import prior_art as pa
from decisive_sat.generators import odd_charges, tseitin
from decisive_sat.measures import adaptive_depth
from decisive_sat.propagation import CompiledCNF, NoPropagation, UnitPropagation
from decisive_sat.tseitin_game import forest_game_value, game_value


def _random_connected(rng: random.Random, count: int):
    out = []
    while len(out) < count:
        g = nx.gnm_random_graph(rng.randint(3, 7), rng.randint(3, 11), seed=rng.randrange(1 << 20))
        if nx.is_connected(g):
            out.append(g)
    return out


def test_edge_rank_known_values() -> None:
    # path with l edges: ceil(log2(l+1)); star K_{1,d}: d; cycle C_n: 1 + ceil(log2 n)
    for length in range(1, 9):
        assert pa.edge_ranking_number(nx.path_graph(length + 1)) == pa.ceil_log2(length + 1)
    for d in range(1, 6):
        assert pa.edge_ranking_number(nx.star_graph(d)) == d
    for n in range(3, 10):
        assert pa.edge_ranking_number(nx.cycle_graph(n)) == 1 + pa.ceil_log2(n)


def test_edge_rank_matches_reference_line_graph_and_edgeless_game() -> None:
    for g in _random_connected(random.Random(5), 25):
        value = pa.edge_ranking_number(g)
        assert value == pa.edge_ranking_reference(g)
        assert value == game_value(g, "edgeless")
        assert value == pa.treedepth(nx.line_graph(g))


def test_ed_forest_matches_forest_game() -> None:
    for g in _random_connected(random.Random(6), 25):
        assert pa.elimination_distance_forest_edges(g) == forest_game_value(g) == game_value(g, "forest")


def test_cnf_depths_match_graph_parameters() -> None:
    for g in (nx.complete_graph(4), nx.circular_ladder_graph(3), nx.from_edgelist([(0, 1), (1, 2), (2, 0), (0, 3)])):
        cc = CompiledCNF(tseitin(g, odd_charges(g, random.Random(2))))
        assert adaptive_depth(UnitPropagation(cc)) == pa.elimination_distance_forest_edges(g)
        assert adaptive_depth(NoPropagation(cc)) == pa.edge_ranking_number(g)


def test_widths_on_known_graphs() -> None:
    assert pa.treewidth_exact(nx.complete_graph(5)) == 4
    assert pa.treewidth_exact(nx.petersen_graph()) == 4
    assert pa.treewidth_exact(nx.grid_2d_graph(3, 4)) == 3
    assert pa.treewidth_exact(nx.path_graph(5)) == 1
    assert pa.pathwidth_exact(nx.path_graph(5)) == 1
    assert pa.pathwidth_exact(nx.cycle_graph(6)) == 2
    assert pa.pathwidth_exact(nx.complete_binary_tree(3) if hasattr(nx, "complete_binary_tree")
                              else nx.balanced_tree(2, 3)) == 2
    assert pa.treedepth(nx.path_graph(7)) == 3
    assert pa.vertex_elimination_distance_forest(nx.complete_graph(4)) == 2


def test_cut_parameters() -> None:
    assert pa.bisection_width_exact(nx.petersen_graph()) == 5
    assert pa.bisection_width_exact(nx.cycle_graph(8)) == 2
    assert abs(pa.edge_expansion_exact(nx.complete_graph(4)) - 2.0) < 1e-9
    assert abs(pa.edge_expansion_exact(nx.cycle_graph(8)) - 0.5) < 1e-9


def test_cubic_generation_counts() -> None:
    graphs = pa.connected_cubic_graphs(12)
    for n, gs in graphs.items():
        assert len(gs) == pa.A002851[n]
        assert all(nx.is_connected(g) and all(d == 3 for _, d in g.degree()) for g in gs)


def test_c1_formula() -> None:
    assert [pa.ladder_c1(k) for k in range(3, 15)] == [4, 5, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9]


def _claw_free_block_graph(h: nx.Graph) -> bool:
    blocks = [set(b) for b in nx.biconnected_components(h)] if h.number_of_edges() else []
    if any(h.subgraph(b).number_of_edges() != len(b) * (len(b) - 1) // 2 for b in blocks):
        return False
    count: dict = {}
    for b in blocks:
        for x in b:
            count[x] = count.get(x, 0) + 1
    return all(k <= 2 for k in count.values())


def _ed_class_on_line_graph(g: nx.Graph) -> int:
    h = nx.line_graph(g)
    memo: dict = {}

    def value(nodes: frozenset) -> int:
        sub = h.subgraph(nodes)
        if not nodes or _claw_free_block_graph(sub):
            return 0
        if not nx.is_connected(sub):
            return max(value(frozenset(c)) for c in nx.connected_components(sub))
        if nodes not in memo:
            memo[nodes] = 1 + min(value(nodes - {x}) for x in nodes)
        return memo[nodes]

    return value(frozenset(h.nodes))


def test_line_forest_elimination_distance_matches_line_graph_definition() -> None:
    graphs = _random_connected(random.Random(8), 15) + [nx.complete_graph(4), nx.cycle_graph(3)]
    for g in graphs:
        value = pa.elimination_distance_line_forests(g)
        assert value == _ed_class_on_line_graph(g)
        assert value <= forest_game_value(g) <= value + 1
