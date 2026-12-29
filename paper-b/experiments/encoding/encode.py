"""Hybrid Tseitin formulas under TWO CNF encodings of the nonlinear vertices.

Every vertex v imposes g_v(incident edges) = accept on its incident edge
variables.  Linear vertices use XOR (parity == charge); the chosen nonlinear
vertices use AND / MAJORITY / a fixed random non-affine function.

Linear (XOR) vertices are ALWAYS encoded with the canonical forbid-CNF in both
encodings, so the Gaussian-elimination backbone (which detects those parity
clauses) is identical across encodings.  Only the NONLINEAR vertices change:

  encoding="direct"
      Nonlinear constraint = one clause per non-accepting assignment over the
      incident edge variables (no auxiliary variables).  This is the sibling's
      load-bearing encoding.

  encoding="aux"
      Nonlinear constraint = a standard Tseitin CNF of a sum-of-products
      (DNF) circuit.  For each ACCEPTING minterm m of g_v we add a fresh
      auxiliary "product-gate" variable p_m with the full double-implication
      p_m <-> (lit_1 AND ... AND lit_d), and one output clause
      (p_{m1} OR ... OR p_{m|A|}) forcing at least one accepting product to
      hold.  Edge variables now appear only in 2-literal gate clauses and the
      product clauses; the single wide forbid-clause-set over edges is gone.
      Aux vars are functionally defined by the edges (full equivalence gates).

Variable numbering: edge variables are 1..m (m = #edges); auxiliary variables
are m+1, m+2, ...  (so edge_mask = (1<<m)-1).
"""

from __future__ import annotations

import random
from functools import lru_cache

from engine import CNF, Graph


def _affine_functions(d):
    out = []
    for a in range(1 << d):
        for a0 in (0, 1):
            acc = frozenset(
                x for x in range(1 << d)
                if (bin(x & a).count("1") & 1) ^ a0 == 1
            )
            out.append(acc)
    return out


@lru_cache(maxsize=None)
def _random_nonaffine(d, seed):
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


def accepts(func_type, bits, chi, seed=2026):
    """Does constraint `func_type` with charge `chi` accept assignment `bits`?
    bits: tuple of 0/1 (one per incident edge).  Degree<=1 falls back to XOR."""
    d = len(bits)
    s = sum(bits)
    if d <= 1 or func_type == "xor":
        return (s & 1) == chi
    if func_type == "and":
        return (1 if s == d else 0) == chi
    if func_type == "maj":
        return (1 if s * 2 > d else 0) == chi
    if func_type == "rand":
        truth = _random_nonaffine(d, seed)
        x = 0
        for i, b in enumerate(bits):
            if b:
                x |= 1 << i
        return truth[x] == chi
    raise ValueError(func_type)


def accepting_minterms(func_type, d, chi, seed=2026):
    out = []
    for mask in range(1 << d):
        bits = tuple((mask >> i) & 1 for i in range(d))
        if accepts(func_type, bits, chi, seed):
            out.append(bits)
    return out


# --------------------------------------------------------------------------- #
# Encodings of a single vertex constraint
# --------------------------------------------------------------------------- #
def direct_vertex_clauses(incident_vars, func_type, chi, seed=2026):
    """Forbid every non-accepting assignment (no aux vars)."""
    d = len(incident_vars)
    clauses = []
    for mask in range(1 << d):
        bits = tuple((mask >> i) & 1 for i in range(d))
        if not accepts(func_type, bits, chi, seed):
            clause = [var if b == 0 else -var for var, b in zip(incident_vars, bits)]
            clauses.append(clause)
    return clauses


def aux_vertex_clauses(incident_vars, func_type, chi, next_aux, seed=2026):
    """Tseitin CNF of the DNF (sum-of-products) circuit for g_v = accept.

    Returns (clauses, next_aux, aux_vars).  Each accepting minterm gets a fresh
    product-gate aux var p with p <-> AND(literals); output = OR of all p = 1.
    """
    d = len(incident_vars)
    minterms = accepting_minterms(func_type, d, chi, seed)
    clauses = []
    aux_vars = []
    for bits in minterms:
        p = next_aux
        next_aux += 1
        aux_vars.append(p)
        # literal that must be TRUE for this minterm: +var if bit==1 else -var
        lits = [var if b == 1 else -var for var, b in zip(incident_vars, bits)]
        # p -> lit_i      : (-p OR lit_i)
        for lit in lits:
            clauses.append([-p, lit])
        # (AND lit_i) -> p : (p OR -lit_1 OR ... OR -lit_d)
        clauses.append([p] + [-lit for lit in lits])
    # output constraint: at least one accepting product holds
    if aux_vars:
        clauses.append([p for p in aux_vars])
    else:
        clauses.append([])  # unsatisfiable local constraint (no accepting assignment)
    return clauses, next_aux, aux_vars


# --------------------------------------------------------------------------- #
# Whole-formula builder
# --------------------------------------------------------------------------- #
def build(graph: Graph, charges: dict, nonlinear=None, func_type="xor",
          encoding="direct", seed=2026, name=None):
    """Build the hybrid Tseitin CNF under `encoding` ('direct' or 'aux').

    Linear vertices: always direct forbid-CNF XOR.  Nonlinear vertices: direct
    forbid-CNF or aux (Tseitin circuit), per `encoding`.
    """
    nonlinear = set(nonlinear or [])
    edges = graph.edges
    m = len(edges)
    edge_var = {e: i + 1 for i, e in enumerate(edges)}
    clauses = []
    next_aux = m + 1
    aux_by_vertex = {}
    for v in graph.nodes:
        incident = [edge_var[tuple(sorted((v, u), key=repr))] for u in graph.neighbors(v)]
        chi = charges.get(v, 0) % 2
        if v not in nonlinear:
            clauses.extend(direct_vertex_clauses(incident, "xor", chi, seed))
        elif encoding == "direct":
            clauses.extend(direct_vertex_clauses(incident, func_type, chi, seed))
        elif encoding == "aux":
            cl, next_aux, auxv = aux_vertex_clauses(incident, func_type, chi, next_aux, seed)
            clauses.extend(cl)
            aux_by_vertex[repr(v)] = auxv
        else:
            raise ValueError(encoding)
    num_vars = next_aux - 1
    meta = {
        "family": "tseitin-hybrid",
        "encoding": encoding,
        "func_type": func_type,
        "k": len(nonlinear),
        "num_edges": m,
        "num_vars": num_vars,
        "num_aux": num_vars - m,
        "edge_mask": (1 << m) - 1,
        "aux_mask": ((1 << num_vars) - 1) & ~((1 << m) - 1),
        "aux_by_vertex": aux_by_vertex,
    }
    return CNF.build(num_vars, clauses, name or f"hybrid-{encoding}", meta)


# --------------------------------------------------------------------------- #
# cov(G, W): 2-core covering predictor (the sibling's exact k=1 / general law)
# --------------------------------------------------------------------------- #
def two_core_edge_set(graph):
    from engine import two_core_vertices
    core = two_core_vertices(graph)
    edges = graph.edges
    core_edges = set(i for i, (u, v) in enumerate(edges) if u in core and v in core)
    return core_edges, edges


def incident_core_edges(graph, vertex, core_edges, edges):
    return set(i for i in core_edges if vertex in edges[i])


def cov(graph, N):
    """min |S| over S subset of 2-core edges s.t. every v in N keeps <=1 free
    incident 2-core edge.  Exact subset search over the relevant edges."""
    import itertools
    core_edges, edges = two_core_edge_set(graph)
    inc = {v: incident_core_edges(graph, v, core_edges, edges) for v in N}
    relevant = sorted(set().union(*inc.values()) if inc else set())
    need = {v: max(0, len(inc[v]) - 1) for v in N}
    for size in range(0, len(relevant) + 1):
        for S in itertools.combinations(relevant, size):
            Sset = set(S)
            if all(len(inc[v] & Sset) >= need[v] for v in N):
                return size
    return 0
