"""Hybrid Tseitin formulas: linear (XOR) vertices plus k NONLINEAR vertices.

Every vertex v imposes a Boolean constraint g_v(incident edges) = 1 on its
incident edge variables.  Linear vertices use g_v = [XOR(edges) == charge].
Nonlinear vertices replace XOR with AND / MAJORITY / a random non-affine
function.  All constraints use the SAME canonical forbid-CNF encoding (see
engine.py docstring), so the existing UP / backdoor / decision-tree code applies
uniformly.

Nonlinear function definitions (d = vertex degree, chi = vertex charge bit):
  * xor : accept iff parity(x) == chi                       (linear baseline)
  * and : accept iff (x_1 AND ... AND x_d) == chi
            chi=1 -> only all-ones accepted (CNF = d unit clauses)
            chi=0 -> all but all-ones        (CNF = one width-d clause)
  * maj : accept iff MAJ(x) == chi, MAJ(x)=1 iff sum(x) > d/2 (strict)
  * rand: accept iff h_d(x) == chi, where h_d is a fixed balanced random
            non-affine function of d bits (keyed by degree d and seed)

These are the raw local constraints; satisfiability of the whole formula is
reported per instance (no longer governed by a simple parity rule once k>=1).
"""

from __future__ import annotations

import random
from functools import lru_cache

from engine import CNF, Graph


def _affine_functions(d):
    """All affine predicates on d bits as frozensets of accepted integers."""
    out = []
    for a in range(1 << d):           # linear coefficient vector
        for a0 in (0, 1):
            acc = frozenset(
                x for x in range(1 << d)
                if (bin(x & a).count("1") & 1) ^ a0 == 1
            )
            out.append(acc)
    return out


@lru_cache(maxsize=None)
def _random_nonaffine(d, seed):
    """A random non-affine function h_d, as a truth table tuple over 0..2^d-1.

    For d >= 3 we require it balanced (|preimage(1)| = 2^(d-1)), matching XOR.
    On d == 2 every balanced function is affine, so we drop balance and pick a
    random non-constant non-affine function (an unbalanced 1-or-3 split).
    """
    affine = set(_affine_functions(d))
    rng = random.Random(f"{seed}-{d}-rand-nonaffine")
    points = list(range(1 << d))
    if d >= 3:
        for _ in range(100000):
            ones = frozenset(rng.sample(points, 1 << (d - 1)))
            if ones not in affine:
                return tuple(1 if x in ones else 0 for x in points)
    else:
        for _ in range(100000):
            size = rng.randint(1, (1 << d) - 1)
            ones = frozenset(rng.sample(points, size))
            if ones not in affine:
                return tuple(1 if x in ones else 0 for x in points)
    raise RuntimeError(f"could not find non-affine function for d={d}")


def is_nonaffine(d, truth):
    return frozenset(x for x in range(1 << d) if truth[x]) not in set(_affine_functions(d))


def accepts(func_type, bits, chi, seed=2026):
    """Does constraint `func_type` with charge `chi` accept assignment `bits`?

    bits is a tuple of 0/1 of length d, ordered as the incident-edge list.
    """
    d = len(bits)
    s = sum(bits)
    # A degree<=1 vertex cannot be made nonlinear: every function of <=1 bit is
    # affine (AND/MAJ/identity all coincide with it).  Fall back to XOR.
    if d <= 1 or func_type == "xor":
        return (s & 1) == chi
    if func_type == "and":
        allone = 1 if s == d else 0
        return allone == chi
    if func_type == "maj":
        maj = 1 if s * 2 > d else 0
        return maj == chi
    if func_type == "rand":
        truth = _random_nonaffine(d, seed)
        x = 0
        for i, b in enumerate(bits):
            if b:
                x |= 1 << i
        return (truth[x] == chi)
    raise ValueError(func_type)


def vertex_clauses(incident_vars, func_type, chi, seed=2026):
    """Canonical forbid-CNF for a single vertex constraint.

    incident_vars: list of DIMACS var ids (one per incident edge), in order.
    Returns a list of clauses forbidding every non-accepting assignment.
    """
    d = len(incident_vars)
    clauses = []
    for mask in range(1 << d):
        bits = tuple((mask >> i) & 1 for i in range(d))
        if not accepts(func_type, bits, chi, seed):
            # clause false only at this assignment
            clause = []
            for var, b in zip(incident_vars, bits):
                clause.append(var if b == 0 else -var)
            clauses.append(clause)
    return clauses


def tseitin_perturbed(graph: Graph, charges: dict, nonlinear=None, func_type="xor",
                      seed=2026, name="hybrid"):
    """Build the hybrid Tseitin CNF.

    graph      : connected Graph.
    charges    : dict vertex -> 0/1 charge.
    nonlinear  : set/list of vertices whose XOR is replaced by `func_type`.
    func_type  : nonlinear function family for the perturbed vertices.
    """
    nonlinear = set(nonlinear or [])
    edges = graph.edges
    edge_var = {e: i + 1 for i, e in enumerate(edges)}
    clauses = []
    for v in graph.nodes:
        incident = [edge_var[tuple(sorted((v, u), key=repr))] for u in graph.neighbors(v)]
        chi = charges.get(v, 0) % 2
        ft = func_type if v in nonlinear else "xor"
        clauses.extend(vertex_clauses(incident, ft, chi, seed))
    meta = {
        "family": "tseitin-hybrid",
        "func_type": func_type,
        "k": len(nonlinear),
        "nonlinear": sorted(nonlinear, key=repr),
        "graph_edges": len(edges),
        "graph_vertices": graph.num_nodes(),
        "cyclomatic": len(edges) - graph.num_nodes() + 1,  # connected
    }
    return CNF.build(len(edges), clauses, name, meta)


def odd_charges(graph: Graph, reference=None):
    """Charges summing to odd parity: 1 on a single reference vertex, else 0.

    If `reference` is given it carries the charge; otherwise the first node does.
    """
    nodes = graph.nodes
    ref = reference if reference is not None else nodes[0]
    return {ref: 1}
