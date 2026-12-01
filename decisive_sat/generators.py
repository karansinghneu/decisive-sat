"""Instance families, including adversarial constructions against the hypothesis."""

from __future__ import annotations

import itertools
import random
from typing import Callable

import networkx as nx

from decisive_sat.circuits import (
    and_chain,
    random_circuit,
    random_formula_tree,
    tseitin_encode,
    xor_balanced,
    xor_chain,
    xor_chain_miter,
)
from decisive_sat.cnf import CNF, rename


def _random_clause(variables: list[int], k: int, rng: random.Random) -> tuple[int, ...]:
    chosen = rng.sample(variables, k)
    return tuple(v if rng.random() < 0.5 else -v for v in chosen)


def random_kcnf(n: int, m: int, k: int, rng: random.Random, name: str | None = None) -> CNF:
    """Uniform random k-CNF with ``m`` distinct clauses over ``n`` variables."""
    variables = list(range(1, n + 1))
    clauses: set[tuple[int, ...]] = set()
    guard = 0
    while len(clauses) < m and guard < 100 * m:
        clauses.add(tuple(sorted(_random_clause(variables, k, rng), key=abs)))
        guard += 1
    return CNF.build(n, clauses, name or f"random{k}cnf-n{n}-m{m}", {"family": "random", "k": k})


def planted_kcnf(n: int, m: int, k: int, rng: random.Random) -> CNF:
    """Random k-CNF conditioned on satisfying a hidden assignment."""
    hidden = [rng.random() < 0.5 for _ in range(n)]
    variables = list(range(1, n + 1))
    clauses: set[tuple[int, ...]] = set()
    guard = 0
    while len(clauses) < m and guard < 200 * m:
        guard += 1
        clause = _random_clause(variables, k, rng)
        if any((lit > 0) == hidden[abs(lit) - 1] for lit in clause):
            clauses.add(tuple(sorted(clause, key=abs)))
    return CNF.build(n, clauses, f"planted{k}cnf-n{n}-m{m}", {"family": "planted", "k": k})


def tseitin(graph: nx.Graph, charges: dict, name: str = "tseitin") -> CNF:
    """Tseitin parity formula: one variable per edge, one XOR per vertex.

    Vertex ``v`` asserts that the sum of its incident edge variables equals
    ``charges[v]`` mod 2; the formula is UNSAT iff some connected component has
    odd total charge.  Each constraint is encoded by the ``2^(d-1)`` clauses
    forbidding wrong-parity assignments.
    """
    edges = sorted(tuple(sorted(e, key=repr)) for e in graph.edges)
    edge_var = {e: i + 1 for i, e in enumerate(edges)}
    clauses = []
    for vertex in graph.nodes:
        incident = [edge_var[tuple(sorted((vertex, u), key=repr))] for u in graph.neighbors(vertex)]
        charge = charges.get(vertex, 0) % 2
        for bits in itertools.product((0, 1), repeat=len(incident)):
            if sum(bits) % 2 != charge:
                clauses.append([var if bit == 0 else -var for var, bit in zip(incident, bits)])
    components = nx.number_connected_components(graph)
    meta = {
        "family": "tseitin",
        "graph_vertices": graph.number_of_nodes(),
        "graph_edges": graph.number_of_edges(),
        "cyclomatic": graph.number_of_edges() - graph.number_of_nodes() + components,
        "total_charge": sum(charges.get(v, 0) for v in graph.nodes) % 2,
        "edges": edges,
    }
    return CNF.build(len(edges), clauses, name, meta)


def odd_charges(graph: nx.Graph, rng: random.Random | None = None) -> dict:
    """Charges with odd total parity (random if ``rng`` is given)."""
    nodes = list(graph.nodes)
    if rng is None:
        return {nodes[0]: 1}
    charges = {v: rng.randrange(2) for v in nodes}
    if sum(charges.values()) % 2 == 0:
        charges[nodes[0]] ^= 1
    return charges


def even_charges(graph: nx.Graph, rng: random.Random | None = None) -> dict:
    """Charges with even total parity (random if ``rng`` is given)."""
    charges = odd_charges(graph, rng)
    first = next(iter(graph.nodes))
    charges[first] = charges.get(first, 0) ^ 1
    return charges


def connected_random_regular(degree: int, vertices: int, rng: random.Random) -> nx.Graph:
    """Connected random regular (multi-edge free) graph; expander-like w.h.p."""
    for _ in range(1000):
        graph = nx.random_regular_graph(degree, vertices, seed=rng.randrange(1 << 30))
        if nx.is_connected(graph):
            return graph
    raise RuntimeError("failed to sample a connected regular graph")


def pigeonhole(pigeons: int, holes: int) -> CNF:
    """PHP: every pigeon in some hole, no two pigeons share a hole."""
    def var(i: int, j: int) -> int:
        return i * holes + j + 1

    clauses = [[var(i, j) for j in range(holes)] for i in range(pigeons)]
    for j in range(holes):
        for i, k in itertools.combinations(range(pigeons), 2):
            clauses.append([-var(i, j), -var(k, j)])
    return CNF.build(pigeons * holes, clauses, f"php-{pigeons}-{holes}", {"family": "pigeonhole"})


def parity_direct(n: int, parity: int = 1) -> CNF:
    """Single XOR over all ``n`` variables, encoded by ``2^(n-1)`` clauses of width n."""
    clauses = []
    for bits in itertools.product((0, 1), repeat=n):
        if sum(bits) % 2 != parity:
            clauses.append([v + 1 if b == 0 else -(v + 1) for v, b in enumerate(bits)])
    return CNF.build(n, clauses, f"parity-direct-{n}", {"family": "parity"})


def complete_formula(n: int) -> CNF:
    """All ``2^n`` full-width clauses: UNSAT, and no clause is ever unit early."""
    clauses = [[v + 1 if b == 0 else -(v + 1) for v, b in enumerate(bits)] for bits in itertools.product((0, 1), repeat=n)]
    return CNF.build(n, clauses, f"complete-{n}", {"family": "complete"})


def implication_chain(n: int, unsat: bool = True) -> CNF:
    """x1, x1 -> x2, ..., x_{n-1} -> x_n, and optionally not x_n (deep, zero decisions)."""
    clauses = [[1]] + [[-i, i + 1] for i in range(1, n)]
    if unsat:
        clauses.append([-n])
    return CNF.build(n, clauses, f"chain-{n}-{'unsat' if unsat else 'sat'}", {"family": "chain", "circuit_depth": n})


def pebbling_pyramid(height: int) -> CNF:
    """Pebbling contradiction on a pyramid: Horn, deep, refuted by unit propagation alone."""
    index: dict[tuple[int, int], int] = {}
    for level in range(height):
        for position in range(height - level):
            index[(level, position)] = len(index) + 1
    clauses = [[index[(0, p)]] for p in range(height)]
    for level in range(1, height):
        for position in range(height - level):
            a = index[(level - 1, position)]
            b = index[(level - 1, position + 1)]
            clauses.append([-a, -b, index[(level, position)]])
    clauses.append([-index[(height - 1, 0)]])
    return CNF.build(len(index), clauses, f"pebbling-pyramid-{height}", {"family": "pebbling", "circuit_depth": height})


def random_horn(n: int, m: int, k: int, rng: random.Random) -> CNF:
    """Random Horn formula (at most one positive literal per clause) with some facts."""
    variables = list(range(1, n + 1))
    clauses: set[tuple[int, ...]] = set()
    for v in rng.sample(variables, max(1, n // 5)):
        clauses.add((v,))
    guard = 0
    while len(clauses) < m and guard < 100 * m:
        guard += 1
        chosen = rng.sample(variables, k)
        head = chosen[0] if rng.random() < 0.8 else None
        clause = tuple(sorted([head] if head else [], key=abs)) + tuple(-v for v in chosen[1:])
        clauses.add(tuple(sorted(clause, key=abs)))
    return CNF.build(n, clauses, f"horn-n{n}-m{m}", {"family": "horn"})


def disjoint_pairs(pairs: int) -> CNF:
    """(x1 or y1) and ... and (xk or yk): trivially easy, yet needs k decisions to certify."""
    clauses = [[2 * i + 1, 2 * i + 2] for i in range(pairs)]
    return CNF.build(2 * pairs, clauses, f"disjoint-pairs-{pairs}", {"family": "pairs"})


def random_xorsat(n: int, m: int, k: int, rng: random.Random, planted: bool = False) -> CNF:
    """Random k-XOR system encoded directly as CNF (hidden linear dependencies).

    With ``planted=True`` parities agree with a hidden solution (SAT);
    otherwise parities are uniform, so systems with ``m`` well above ``n`` are
    UNSAT with high probability.
    """
    hidden = [rng.randrange(2) for _ in range(n)]
    clauses = []
    constraints = []
    for _ in range(m):
        variables = rng.sample(range(1, n + 1), k)
        if planted:
            parity = sum(hidden[v - 1] for v in variables) % 2
        else:
            parity = rng.randrange(2)
        constraints.append((variables, parity))
    for variables, parity in constraints:
        for bits in itertools.product((0, 1), repeat=k):
            if sum(bits) % 2 != parity:
                clauses.append([v if b == 0 else -v for v, b in zip(variables, bits)])
    return CNF.build(n, clauses, f"xorsat{k}-n{n}-m{len(constraints)}", {"family": "xorsat"})


def band_3cnf(n: int, m: int, rng: random.Random) -> CNF:
    """Chain-like random 3-CNF whose clauses live on windows {i, i+1, i+2}."""
    clauses: set[tuple[int, ...]] = set()
    guard = 0
    while len(clauses) < m and guard < 100 * m:
        guard += 1
        start = rng.randrange(1, n - 1)
        window = [start, start + 1, start + 2]
        clauses.add(tuple(v if rng.random() < 0.5 else -v for v in window))
    return CNF.build(n, clauses, f"band3-n{n}-m{m}", {"family": "band"})


def tree_2cnf(n: int, rng: random.Random, extra_units: int = 1) -> CNF:
    """2-CNF whose primal graph is a random tree (one or two clauses per edge)."""
    tree_edges = [(rng.randrange(i), i) for i in range(1, n)]
    clauses = []
    for u, v in tree_edges:
        for _ in range(rng.choice((1, 2))):
            clauses.append([(u + 1) * rng.choice((1, -1)), (v + 1) * rng.choice((1, -1))])
    for v in rng.sample(range(1, n + 1), extra_units):
        clauses.append([v * rng.choice((1, -1))])
    return CNF.build(n, clauses, f"tree2cnf-n{n}", {"family": "tree"})


def pad_equivalences(cnf: CNF, copies: int, rng: random.Random) -> CNF:
    """Replace each variable by ``copies`` equivalent copies used at random positions.

    Adds the equivalence chain x = x' = x'' (binary clauses) and rewrites each
    occurrence of ``x`` with a random copy, so the redundancy is hidden in the
    clause structure but recoverable by propagation.
    """
    n = cnf.num_vars
    copy_ids = {v: [v] + [n * j + v for j in range(1, copies)] for v in range(1, n + 1)}
    clauses = []
    for clause in cnf.clauses:
        clauses.append([rng.choice(copy_ids[abs(lit)]) * (1 if lit > 0 else -1) for lit in clause])
    for v, ids in copy_ids.items():
        for a, b in zip(ids, ids[1:]):
            clauses.append([-a, b])
            clauses.append([a, -b])
    meta = dict(cnf.meta)
    meta.update(family="padded-equiv", base=cnf.name, copies=copies)
    return CNF.build(n * copies, clauses, f"{cnf.name}-equiv{copies}", meta)


def pad_irrelevant(cnf: CNF, extra: int) -> CNF:
    """Add ``extra`` variables that occur in no clause."""
    meta = dict(cnf.meta)
    meta.update(family="padded-irrelevant", base=cnf.name)
    return CNF.build(cnf.num_vars + extra, cnf.clauses, f"{cnf.name}-irrel{extra}", meta)


def escape_hatch(cnf: CNF) -> CNF:
    """Add a fresh variable ``y`` to every clause: ``y = 1`` satisfies everything.

    Certification needs one decision, but *deciding* every branch (strong
    backdoor) still requires refuting ``F`` on the branch ``y = 0``.
    """
    y = cnf.num_vars + 1
    clauses = [list(clause) + [y] for clause in cnf.clauses]
    meta = dict(cnf.meta)
    meta.update(family="escape-hatch", base=cnf.name)
    return CNF.build(y, clauses, f"{cnf.name}-escape", meta)


def disjoint_union(first: CNF, second: CNF) -> CNF:
    """Conjunction of two formulas on disjoint variables."""
    shift = first.num_vars
    clauses = list(first.clauses) + [[lit + shift if lit > 0 else lit - shift for lit in clause] for clause in second.clauses]
    return CNF.build(first.num_vars + second.num_vars, clauses, f"{first.name}+{second.name}", {"family": "union"})


def hide(cnf: CNF, rng: random.Random) -> CNF:
    """Random variable permutation and polarity flips (an isomorphic copy)."""
    permutation = list(range(1, cnf.num_vars + 1))
    rng.shuffle(permutation)
    flips = [rng.random() < 0.5 for _ in range(cnf.num_vars)]
    return rename(cnf, permutation, flips, f"{cnf.name}-hidden")


def circuit_family(kind: str, size: int, rng: random.Random) -> CNF:
    """Circuit-derived CNFs with controlled depth, fan-in and fan-out."""
    if kind == "and-chain-false":
        return tseitin_encode(and_chain(size), False, f"and-chain-{size}-false")
    if kind == "and-chain-true":
        return tseitin_encode(and_chain(size), True, f"and-chain-{size}-true")
    if kind == "xor-chain":
        circuit, _ = xor_chain(size)
        return tseitin_encode(circuit, True, f"xor-chain-{size}")
    if kind == "xor-balanced":
        return tseitin_encode(xor_balanced(size), True, f"xor-balanced-{size}")
    if kind == "miter-identity":
        return tseitin_encode(xor_chain_miter(size, list(range(size))), True, f"miter-id-{size}")
    if kind == "miter-random":
        order = list(range(size))
        rng.shuffle(order)
        return tseitin_encode(xor_chain_miter(size, order), True, f"miter-rand-{size}")
    if kind == "random-deep":
        return tseitin_encode(random_circuit(size, 2 * size, rng, window=3), True, f"circuit-deep-{size}")
    if kind == "random-shallow":
        return tseitin_encode(random_circuit(size, 2 * size, rng), True, f"circuit-shallow-{size}")
    if kind == "formula-tree":
        return tseitin_encode(random_formula_tree(size, 2 * size, rng), True, f"formula-tree-{size}")
    raise ValueError(f"unknown circuit family {kind!r}")


FamilyBuilder = Callable[[int, random.Random], CNF]
