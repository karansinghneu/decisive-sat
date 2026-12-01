"""Structural and propagation statistics of CNF formulas (candidate "predictors")."""

from __future__ import annotations

import logging
import math
import random
from collections import Counter
from typing import Any

import networkx as nx
import numpy as np

from decisive_sat.cnf import CNF, iter_bits, popcount
from decisive_sat.propagation import CONFLICT, OPEN, CompiledCNF, UnitPropagation

LOGGER = logging.getLogger(__name__)

EXACT_TREEWIDTH_MAX_VERTICES = 12


def primal_graph(cnf: CNF) -> nx.Graph:
    """Variables adjacent iff they share a clause (unused variables excluded)."""
    graph = nx.Graph()
    graph.add_nodes_from(cnf.used_variables())
    for clause in cnf.clauses:
        variables = [abs(lit) for lit in clause]
        for i, u in enumerate(variables):
            for v in variables[i + 1:]:
                graph.add_edge(u, v)
    return graph


def incidence_graph(cnf: CNF) -> nx.Graph:
    """Bipartite variable-clause graph with edge attribute ``sign``."""
    graph = nx.Graph()
    for var in cnf.used_variables():
        graph.add_node(("v", var), kind="var")
    for index, clause in enumerate(cnf.clauses):
        graph.add_node(("c", index), kind="clause")
        for lit in clause:
            graph.add_edge(("v", abs(lit)), ("c", index), sign=1 if lit > 0 else -1)
    return graph


def literal_clause_graph(cnf: CNF) -> nx.Graph:
    """Literal-clause graph used by message-passing SAT models (e.g. NeuroSAT).

    Nodes are clauses and literals (``kind`` attribute); literal nodes connect to
    the clauses containing them and to their complementary literal.  Names of
    variables are not visible to invariants computed on this graph.
    """
    graph = nx.Graph()
    for var in range(1, cnf.num_vars + 1):
        graph.add_node(("l", var), kind="lit")
        graph.add_node(("l", -var), kind="lit")
        graph.add_edge(("l", var), ("l", -var), kind="complement")
    for index, clause in enumerate(cnf.clauses):
        graph.add_node(("c", index), kind="clause")
        for lit in clause:
            graph.add_edge(("l", lit), ("c", index), kind="member")
    return graph


def wl_hash(cnf: CNF, iterations: int = 6) -> str:
    """1-dimensional Weisfeiler-Leman hash of the literal-clause graph.

    Formulas with equal hashes are (up to hash collisions) indistinguishable by
    colour refinement, hence by standard message-passing neural networks run
    for at most ``iterations`` rounds on this representation.
    """
    graph = literal_clause_graph(cnf)
    return nx.weisfeiler_lehman_graph_hash(graph, node_attr="kind", edge_attr="kind", iterations=iterations)


def exact_treewidth(graph: nx.Graph) -> int:
    """Exact treewidth by the O*(2^n) dynamic program over vertex subsets.

    Uses TW(S) = min_{v in S} max(TW(S - v), |Q(S - v, v)|) where Q(S, v) is
    the set of vertices outside S + v reachable from v through S.
    """
    nodes = list(graph.nodes)
    n = len(nodes)
    if n == 0:
        return -1
    index = {node: i for i, node in enumerate(nodes)}
    adjacency = [0] * n
    for u, v in graph.edges:
        adjacency[index[u]] |= 1 << index[v]
        adjacency[index[v]] |= 1 << index[u]

    def q_size(subset: int, vertex: int) -> int:
        component = 1 << vertex
        frontier = component
        inside = subset | component
        while frontier:
            reach = 0
            for w in iter_bits(frontier):
                reach |= adjacency[w]
            reach &= inside & ~component
            component |= reach
            frontier = reach
        neighbours = 0
        for w in iter_bits(component):
            neighbours |= adjacency[w]
        return popcount(neighbours & ~inside)

    tw = {0: -1}
    for size in range(1, n + 1):
        for combo in _subsets_of_size(n, size):
            best = n
            for v in iter_bits(combo):
                rest = combo & ~(1 << v)
                value = max(tw[rest], q_size(rest, v))
                if value < best:
                    best = value
            tw[combo] = best
    return tw[(1 << n) - 1]


def _subsets_of_size(n: int, size: int):
    """Yield bitmasks of ``size``-subsets of ``range(n)`` (Gosper's hack)."""
    if size == 0:
        yield 0
        return
    subset = (1 << size) - 1
    limit = 1 << n
    while subset < limit:
        yield subset
        low = subset & -subset
        ripple = subset + low
        subset = (((ripple ^ subset) >> 2) // low) | ripple


def treewidth_upper_bound(graph: nx.Graph) -> int:
    """Min-fill-in heuristic upper bound on treewidth (networkx)."""
    if graph.number_of_nodes() == 0:
        return -1
    from networkx.algorithms.approximation import treewidth_min_fill_in

    width, _ = treewidth_min_fill_in(graph)
    return int(width)


def spectral_gap(graph: nx.Graph) -> float:
    """Second-smallest eigenvalue of the normalised Laplacian (expansion proxy)."""
    if graph.number_of_nodes() < 2 or not nx.is_connected(graph):
        return 0.0
    adjacency = nx.to_numpy_array(graph, dtype=float)
    degrees = adjacency.sum(axis=1)
    scale = 1.0 / np.sqrt(degrees)
    laplacian = np.eye(len(degrees)) - scale[:, None] * adjacency * scale[None, :]
    eigenvalues = np.linalg.eigvalsh(laplacian)
    return float(eigenvalues[1])


def _up_rounds(compiled: CompiledCNF, t: int, f: int) -> tuple[int, int, int]:
    """Layered unit propagation: returns (status, number of rounds, implied count)."""
    rounds = 0
    implied = 0
    while True:
        new_t = 0
        new_f = 0
        assigned = t | f
        for pos_mask, neg_mask in compiled.pairs:
            if pos_mask & t or neg_mask & f:
                continue
            free_pos = pos_mask & ~assigned
            free_neg = neg_mask & ~assigned
            free = popcount(free_pos) + popcount(free_neg)
            if free == 0:
                return CONFLICT, rounds, implied
            if free == 1:
                new_t |= free_pos
                new_f |= free_neg
        if new_t & new_f:
            return CONFLICT, rounds + 1, implied + popcount(new_t | new_f)
        if not (new_t | new_f):
            return OPEN, rounds, implied
        rounds += 1
        implied += popcount(new_t) + popcount(new_f)
        t |= new_t
        f |= new_f


def propagation_statistics(cnf: CNF, samples: int = 64, seed: int = 0) -> dict[str, float]:
    """How much unit propagation reveals from few decisions."""
    compiled = CompiledCNF(cnf)
    up = UnitPropagation(compiled)
    status, t0, f0 = up.closure(0, 0)
    stats: dict[str, float] = {
        "up_root_status": float(status),
        "up_root_implied": float(popcount(t0 | f0)),
    }
    if status != OPEN:
        stats.update(
            failed_literals=0.0,
            up_gain_mean=0.0,
            up_gain_max=0.0,
            up_rounds_max=0.0,
            up_decided_frac_25=1.0,
            up_decided_frac_50=1.0,
        )
        return stats
    base = popcount(t0 | f0)
    gains = []
    failed = 0
    max_rounds = 0
    for var in iter_bits(compiled.active_mask(t0, f0)):
        for value in (True, False):
            status1, t1, f1 = up.extend(t0, f0, var, value)
            if status1 == CONFLICT:
                failed += 1
                gains.append(float(len(cnf.used_variables()) - base))
            else:
                gains.append(float(popcount(t1 | f1) - base - 1))
            bit = 1 << var
            _, rounds, _ = _up_rounds(compiled, t0 | bit if value else t0, f0 if value else f0 | bit)
            max_rounds = max(max_rounds, rounds)
    rng = random.Random(seed)
    universe = list(iter_bits(compiled.active_mask(t0, f0)))

    def decided_fraction(fraction: float) -> float:
        size = max(1, round(fraction * len(universe)))
        decided = 0
        for _ in range(samples):
            t, f = t0, f0
            for var in rng.sample(universe, min(size, len(universe))):
                if rng.random() < 0.5:
                    t |= 1 << var
                else:
                    f |= 1 << var
            if up.closure(t, f)[0] != OPEN:
                decided += 1
        return decided / samples

    stats.update(
        failed_literals=float(failed),
        up_gain_mean=float(np.mean(gains)) if gains else 0.0,
        up_gain_max=float(np.max(gains)) if gains else 0.0,
        up_rounds_max=float(max_rounds),
        up_decided_frac_25=decided_fraction(0.25),
        up_decided_frac_50=decided_fraction(0.5),
    )
    return stats


def structural_features(cnf: CNF, exact_tw: bool = True) -> dict[str, Any]:
    """Syntactic, graph, and propagation statistics for one formula."""
    used = cnf.used_variables()
    widths = [len(clause) for clause in cnf.clauses] or [0]
    positive = Counter()
    negative = Counter()
    for clause in cnf.clauses:
        for lit in clause:
            (positive if lit > 0 else negative)[abs(lit)] += 1
    occurrences = np.array([positive[v] + negative[v] for v in used] or [0], dtype=float)
    balance = np.array(
        [abs(positive[v] - negative[v]) / max(1, positive[v] + negative[v]) for v in used] or [0.0]
    )
    pure = sum(1 for v in used if positive[v] == 0 or negative[v] == 0)
    horn = sum(1 for clause in cnf.clauses if sum(1 for lit in clause if lit > 0) <= 1)
    graph = primal_graph(cnf)
    degrees = np.array([d for _, d in graph.degree()] or [0], dtype=float)
    components = nx.number_connected_components(graph) if graph.number_of_nodes() else 0
    features: dict[str, Any] = {
        "n": cnf.num_vars,
        "n_used": len(used),
        "m": cnf.num_clauses,
        "size": cnf.size,
        "clause_ratio": cnf.num_clauses / max(1, len(used)),
        "width_min": min(widths),
        "width_mean": float(np.mean(widths)),
        "width_max": max(widths),
        "frac_unit": sum(1 for w in widths if w == 1) / max(1, cnf.num_clauses),
        "frac_binary": sum(1 for w in widths if w == 2) / max(1, cnf.num_clauses),
        "frac_horn": horn / max(1, cnf.num_clauses),
        "occ_mean": float(occurrences.mean()),
        "occ_std": float(occurrences.std()),
        "occ_max": float(occurrences.max()),
        "polarity_imbalance": float(balance.mean()),
        "frac_pure_vars": pure / max(1, len(used)),
        "primal_edges": graph.number_of_edges(),
        "primal_density": nx.density(graph) if graph.number_of_nodes() > 1 else 0.0,
        "primal_deg_mean": float(degrees.mean()),
        "primal_deg_max": float(degrees.max()),
        "primal_components": components,
        "primal_clustering": nx.average_clustering(graph) if graph.number_of_nodes() else 0.0,
        "spectral_gap": spectral_gap(graph),
        "tw_upper": treewidth_upper_bound(graph),
        "cyclomatic_primal": graph.number_of_edges() - graph.number_of_nodes() + components,
        "circuit_depth": cnf.meta.get("circuit_depth", 2),
        "max_fan_in": cnf.meta.get("max_fan_in", max(widths)),
        "max_fan_out": cnf.meta.get("max_fan_out", float(occurrences.max())),
    }
    if exact_tw and graph.number_of_nodes() <= EXACT_TREEWIDTH_MAX_VERTICES:
        features["tw_exact"] = exact_treewidth(graph)
    else:
        features["tw_exact"] = None
    features.update(propagation_statistics(cnf))
    return features


def feature_signature(cnf: CNF) -> tuple:
    """Invariant bundle used for 'matched statistics' comparisons.

    Contains the sorted per-variable (positive, negative) occurrence counts,
    the sorted per-clause (width, negatives) profile, and the sorted degree
    sequence of the primal graph.
    """
    positive = Counter()
    negative = Counter()
    for clause in cnf.clauses:
        for lit in clause:
            (positive if lit > 0 else negative)[abs(lit)] += 1
    variable_profile = tuple(sorted((positive[v], negative[v]) for v in cnf.used_variables()))
    clause_profile = tuple(sorted((len(c), sum(1 for lit in c if lit < 0)) for c in cnf.clauses))
    degree_sequence = tuple(sorted(d for _, d in primal_graph(cnf).degree()))
    return cnf.num_vars, variable_profile, clause_profile, degree_sequence


def log2_or_none(value: int | None) -> float | None:
    """Safe base-2 logarithm used for model counts."""
    if value is None or value <= 0:
        return None
    return math.log2(value)
