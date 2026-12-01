"""Tests for the graph-level Tseitin game solvers and the XOR-miter correspondence."""

from __future__ import annotations

import random

import networkx as nx

from decisive_sat.circuits import tseitin_encode, xor_chain_miter
from decisive_sat.experiments import miter_graph, shifted_order
from decisive_sat.measures import adaptive_depth, strong_backdoor
from decisive_sat.propagation import CompiledCNF, UnitPropagation
from decisive_sat.tseitin_game import (
    cyclomatic_lower_bound,
    cyclomatic_number,
    forest_game_value,
    game_value,
    ladder_strategy_depth,
)


def test_fast_forest_game_matches_reference() -> None:
    rng = random.Random(21)
    checked = 0
    while checked < 30:
        graph = nx.gnm_random_graph(rng.randint(4, 8), rng.randint(5, 12), seed=rng.randrange(1 << 20))
        if not nx.is_connected(graph):
            continue
        value = forest_game_value(graph)
        assert value == game_value(graph, "forest")
        assert cyclomatic_lower_bound(cyclomatic_number(graph)) <= value <= cyclomatic_number(graph)
        checked += 1


def test_ladder_strategy_is_optimal_on_small_ladders() -> None:
    for rungs in range(3, 9):
        assert forest_game_value(nx.circular_ladder_graph(rungs)) == ladder_strategy_depth(rungs)


def test_miter_cnf_matches_its_constraint_graph() -> None:
    rng = random.Random(4)
    for size in (4, 5):
        orders = [shifted_order(size), rng.sample(range(size), size)]
        for order in orders:
            cnf = tseitin_encode(xor_chain_miter(size, order), True)
            graph = miter_graph(size, order)
            up = UnitPropagation(CompiledCNF(cnf))
            assert strong_backdoor(up)[0] == cyclomatic_number(graph)
            assert adaptive_depth(up) == forest_game_value(graph)


def test_degenerate_graphs_have_zero_game_value() -> None:
    single = nx.empty_graph(1)
    tree = nx.path_graph(5)
    for graph in (single, tree):
        assert game_value(graph, "forest") == 0
        assert forest_game_value(graph) == 0
    assert game_value(single, "edgeless") == 0
    assert game_value(tree, "edgeless") > 0


def _lemma_a_prediction(graph: nx.Graph, edges: list, alpha: tuple, charges: dict) -> tuple[int, set]:
    """Status and unassigned edges predicted by Lemma A of REPORT.md §4.4."""
    from decisive_sat.propagation import CONFLICT, OPEN, SAT

    residual = nx.Graph()
    residual.add_nodes_from(graph.nodes)
    residual.add_edges_from(e for e, a in zip(edges, alpha) if a is None)
    charge = dict(charges)
    for e, a in zip(edges, alpha):
        if a is not None:
            for vertex in e:
                charge[vertex] ^= a
    components = [residual.subgraph(c) for c in nx.connected_components(residual)]
    if any(nx.is_forest(k) and sum(charge[x] for x in k) % 2 for k in components):
        return CONFLICT, set()
    if all(nx.is_forest(k) for k in components):
        return SAT, set()
    core = nx.k_core(residual, 2)
    return OPEN, {tuple(sorted(e, key=repr)) for e in core.edges}


def test_lemma_a_unit_propagation_on_tseitin_is_leaf_peeling() -> None:
    """UP conflicts iff an acyclic residual component is odd; OPEN leaves exactly the 2-core."""
    import itertools

    from decisive_sat.generators import tseitin
    from decisive_sat.propagation import OPEN

    cases = [(nx.complete_graph(4), None), (nx.from_edgelist([(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]), 2)]
    for graph, limit in cases:
        nodes = list(graph.nodes)
        vectors = list(itertools.product((0, 1), repeat=len(nodes)))[: limit or None]
        edges = sorted(tuple(sorted(e, key=repr)) for e in graph.edges)
        for bits in vectors:
            charges = dict(zip(nodes, bits))
            up = UnitPropagation(CompiledCNF(tseitin(graph, charges)))
            for alpha in itertools.product((None, 0, 1), repeat=len(edges)):
                t = sum(1 << i for i, a in enumerate(alpha) if a == 1)
                f = sum(1 << i for i, a in enumerate(alpha) if a == 0)
                status, t2, f2 = up.closure(t, f)
                want, core = _lemma_a_prediction(graph, edges, alpha, charges)
                assert status == want
                if status == OPEN:
                    assert {edges[i] for i in range(len(edges)) if not (t2 | f2) >> i & 1} == core
