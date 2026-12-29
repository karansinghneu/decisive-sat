"""Core engine: CNF, bitmask propagators, decisive-information measures, and the
Tseitin edge-deletion game.  Standard library only.

This is a clean reimplementation of the relevant pieces of
the repository root (``decisive_sat/``) (propagation.py, measures.py,
tseitin_game.py).  It is validated against the known pure-Tseitin equalities
(dt_UP = g_forest, sb_UP = cyclomatic number c, sb_gauss = 0) in validate.py.

Conventions
-----------
* Variables numbered 1..n (DIMACS); internally variable v lives in bit (v-1).
* A partial assignment is a pair of disjoint bitmasks (t, f): bits set to true /
  false.
* A clause forbidding a full assignment x in {0,1}^d over vars v_1..v_d is the
  clause that is false *only* at x: literal +v_i if x_i == 0 else -v_i.  This is
  the canonical "forbid every non-accepting assignment" encoding; it is exactly
  how the reference encodes an XOR vertex, and we use it uniformly for every
  vertex constraint (linear or nonlinear).  THIS ENCODING CHOICE IS LOAD-BEARING
  (see NOTES.md).
"""

from __future__ import annotations

import itertools
from collections import defaultdict
from dataclasses import dataclass

CONFLICT, OPEN, SAT = 0, 1, 2
STATUS_NAMES = {CONFLICT: "CONFLICT", OPEN: "OPEN", SAT: "SAT"}


def iter_bits(mask: int):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def popcount(mask: int) -> int:
    return mask.bit_count()


# --------------------------------------------------------------------------- #
# CNF
# --------------------------------------------------------------------------- #
@dataclass
class CNF:
    num_vars: int
    clauses: tuple
    name: str = "cnf"
    meta: dict = None

    @staticmethod
    def build(num_vars, clauses, name="cnf", meta=None):
        norm = []
        seen = set()
        for clause in clauses:
            lits = set(int(l) for l in clause)
            if any(-l in lits for l in lits):
                continue  # tautology
            key = tuple(sorted(lits, key=lambda l: (abs(l), l)))
            if key in seen:
                continue
            seen.add(key)
            norm.append(key)
        return CNF(num_vars, tuple(norm), name, dict(meta or {}))


def evaluate(cnf: CNF, assignment: int) -> bool:
    for clause in cnf.clauses:
        if not any(((assignment >> (abs(l) - 1)) & 1) == (1 if l > 0 else 0) for l in clause):
            return False
    return True


def is_satisfiable_bruteforce(cnf: CNF) -> bool:
    for a in range(1 << cnf.num_vars):
        if evaluate(cnf, a):
            return True
    return False


# --------------------------------------------------------------------------- #
# Compiled CNF + propagators (bitmask)
# --------------------------------------------------------------------------- #
class CompiledCNF:
    def __init__(self, cnf: CNF):
        self.cnf = cnf
        self.n = cnf.num_vars
        self.pos = []
        self.neg = []
        occ_pos = [[] for _ in range(self.n)]
        occ_neg = [[] for _ in range(self.n)]
        self.unit_clauses = []
        self.has_empty = False
        for idx, clause in enumerate(cnf.clauses):
            pm = nm = 0
            for lit in clause:
                var = abs(lit) - 1
                if lit > 0:
                    pm |= 1 << var
                    occ_pos[var].append(idx)
                else:
                    nm |= 1 << var
                    occ_neg[var].append(idx)
            self.pos.append(pm)
            self.neg.append(nm)
            if not clause:
                self.has_empty = True
            elif len(clause) == 1:
                self.unit_clauses.append(idx)
        self.occ_pos = [tuple(x) for x in occ_pos]
        self.occ_neg = [tuple(x) for x in occ_neg]
        self.pairs = list(zip(self.pos, self.neg))

    def all_satisfied(self, t, f):
        for pm, nm in self.pairs:
            if not (pm & t or nm & f):
                return False
        return True

    def branch_candidates(self, t, f):
        assigned = t | f
        counts = defaultdict(int)
        for pm, nm in self.pairs:
            if pm & t or nm & f:
                continue
            for var in iter_bits((pm | nm) & ~assigned):
                counts[var] += 1
        return sorted(counts, key=lambda v: (-counts[v], v))

    def active_mask(self, t, f):
        assigned = t | f
        mask = 0
        for pm, nm in self.pairs:
            if not (pm & t or nm & f):
                mask |= pm | nm
        return mask & ~assigned


def _unit_propagate(cc, t, f, pending):
    pos, neg, occ_pos, occ_neg = cc.pos, cc.neg, cc.occ_pos, cc.occ_neg
    stack = pending
    while stack:
        idx = stack.pop()
        pm, nm = pos[idx], neg[idx]
        if pm & t or nm & f:
            continue
        assigned = t | f
        fp = pm & ~assigned
        fn = nm & ~assigned
        if fp:
            if fn or fp & (fp - 1):
                continue
            t |= fp
            stack.extend(occ_neg[fp.bit_length() - 1])
        elif fn:
            if fn & (fn - 1):
                continue
            f |= fn
            stack.extend(occ_pos[fn.bit_length() - 1])
        else:
            return CONFLICT, t, f
    if cc.all_satisfied(t, f):
        return SAT, t, f
    return OPEN, t, f


class Propagator:
    name = "abstract"

    def __init__(self, cc: CompiledCNF):
        self.cc = cc

    def closure(self, t, f):
        raise NotImplementedError

    def extend(self, t, f, var, value):
        bit = 1 << var
        if (t | f) & bit:
            if bool(t & bit) == value:
                return self.closure(t, f)
            return CONFLICT, t, f
        return self.closure(t | bit, f) if value else self.closure(t, f | bit)

    def branch_candidates(self, t, f):
        return self.cc.branch_candidates(t, f)

    def active_mask(self, t, f):
        return self.cc.active_mask(t, f)


class NoPropagation(Propagator):
    name = "none"

    def closure(self, t, f):
        if t & f:
            return CONFLICT, t, f
        assigned = t | f
        all_sat = True
        for pm, nm in self.cc.pairs:
            if pm & t or nm & f:
                continue
            if not ((pm | nm) & ~assigned):
                return CONFLICT, t, f
            all_sat = False
        return (SAT if all_sat else OPEN), t, f


class UnitPropagation(Propagator):
    name = "up"

    def closure(self, t, f):
        cc = self.cc
        if cc.has_empty or t & f:
            return CONFLICT, t, f
        pending = list(cc.unit_clauses)
        for var in iter_bits(t):
            pending.extend(cc.occ_neg[var])
        for var in iter_bits(f):
            pending.extend(cc.occ_pos[var])
        return _unit_propagate(cc, t, f, pending)

    def extend(self, t, f, var, value):
        bit = 1 << var
        if (t | f) & bit:
            if bool(t & bit) == value:
                return self.closure(t, f)
            return CONFLICT, t, f
        if value:
            return _unit_propagate(self.cc, t | bit, f, list(self.cc.occ_neg[var]))
        return _unit_propagate(self.cc, t, f | bit, list(self.cc.occ_pos[var]))


def detect_xor_constraints(cnf: CNF):
    """Recover XOR constraints encoded as the canonical forbid-CNF.

    A width-k parity x_1+...+x_k = c is the 2^(k-1) clauses forbidding the
    opposite parity.  Group clauses by variable set; a parity class of exactly
    2^(k-1) clauses of one negation-parity is one XOR.
    """
    groups = defaultdict(list)
    for idx, clause in enumerate(cnf.clauses):
        if clause:
            groups[tuple(sorted(abs(l) for l in clause))].append(idx)
    xors = []
    is_xor = [False] * cnf.num_vars if False else [False] * len(cnf.clauses)
    for variables, indices in groups.items():
        width = len(variables)
        by_parity = defaultdict(list)
        for idx in indices:
            neg = sum(1 for l in cnf.clauses[idx] if l < 0)
            by_parity[neg % 2].append(idx)
        mask = 0
        for var in variables:
            mask |= 1 << (var - 1)
        for neg_parity, members in by_parity.items():
            if len(members) == 1 << (width - 1):
                xors.append((mask, 1 - neg_parity))
                for idx in members:
                    is_xor[idx] = True
    return xors, is_xor


class GaussUnitPropagation(Propagator):
    name = "up+gauss"

    def __init__(self, cc: CompiledCNF):
        super().__init__(cc)
        self.up = UnitPropagation(cc)
        self.xors, self.is_xor_clause = detect_xor_constraints(cc.cnf)
        self.plain_pairs = [p for p, isx in zip(cc.pairs, self.is_xor_clause) if not isx]

    def _gauss(self, status, t, f):
        while status == OPEN:
            assigned = t | f
            basis = {}
            for mask, parity in self.xors:
                row_mask = mask & ~assigned
                row_parity = parity ^ (popcount(mask & t) & 1)
                while row_mask:
                    pivot = row_mask.bit_length() - 1
                    if pivot in basis:
                        om, op = basis[pivot]
                        row_mask ^= om
                        row_parity ^= op
                    else:
                        basis[pivot] = [row_mask, row_parity]
                        break
                if not row_mask and row_parity:
                    return CONFLICT, t, f
            for pivot in sorted(basis):
                row = basis[pivot]
                for op_pivot, other in basis.items():
                    if op_pivot > pivot and other[0] >> pivot & 1:
                        other[0] ^= row[0]
                        other[1] ^= row[1]
            new_t, new_f = t, f
            for pivot, (rm, rp) in basis.items():
                if rm == 1 << pivot:
                    if rp:
                        new_t |= rm
                    else:
                        new_f |= rm
            if new_t == t and new_f == f:
                break
            status, t, f = self.up.closure(new_t, new_f)
        if status == OPEN:
            for pm, nm in self.plain_pairs:
                if not (pm & t or nm & f):
                    return OPEN, t, f
            return SAT, t, f
        return status, t, f

    def closure(self, t, f):
        status, t, f = self.up.closure(t, f)
        return self._gauss(status, t, f)

    def extend(self, t, f, var, value):
        status, t, f = self.up.extend(t, f, var, value)
        return self._gauss(status, t, f)


PROPAGATORS = {
    "none": NoPropagation,
    "up": UnitPropagation,
    "up+gauss": GaussUnitPropagation,
}


def make_propagator(name, cnf, compiled=None):
    return PROPAGATORS[name](compiled or CompiledCNF(cnf))


# --------------------------------------------------------------------------- #
# Measures
# --------------------------------------------------------------------------- #
class BudgetExceeded(RuntimeError):
    pass


@dataclass
class Budget:
    limit: int = 4_000_000
    used: int = 0

    def tick(self, amount=1):
        self.used += amount
        if self.used > self.limit:
            raise BudgetExceeded(f"budget {self.limit} exceeded")


def _budget(b):
    return b if b is not None else Budget()


def weak_backdoor(prop, budget=None):
    """Min #decisions after which prop reports SAT, or None if UNSAT."""
    budget = _budget(budget)
    status, t0, f0 = prop.closure(0, 0)
    if status == SAT:
        return 0
    if status == CONFLICT:
        return None
    frontier = {(t0, f0)}
    seen = {(t0, f0)}
    depth = 0
    while frontier:
        depth += 1
        nxt = set()
        for (t, f) in frontier:
            for var in prop.branch_candidates(t, f):
                for value in (True, False):
                    budget.tick()
                    status, t2, f2 = prop.extend(t, f, var, value)
                    if status == SAT:
                        return depth
                    if status == OPEN and (t2, f2) not in seen:
                        seen.add((t2, f2))
                        nxt.add((t2, f2))
        frontier = nxt
    return None


def is_strong_backdoor(prop, variables, budget=None, root=None):
    budget = _budget(budget)
    if root is None:
        status, t0, f0 = prop.closure(0, 0)
        if status != OPEN:
            return True, None
    else:
        t0, f0 = root
    stack = [(t0, f0, 0)]
    count = len(variables)
    while stack:
        t, f, index = stack.pop()
        assigned = t | f
        while index < count and assigned >> variables[index] & 1:
            index += 1
        if index == count:
            return False, (t, f)
        var = variables[index]
        for value in (False, True):
            budget.tick()
            status, t2, f2 = prop.extend(t, f, var, value)
            if status == OPEN:
                stack.append((t2, f2, index + 1))
    return True, None


def _extend_to_maximal_open(prop, t, f, rng, budget=None):
    import random  # noqa
    progress = True
    while progress:
        progress = False
        candidates = prop.branch_candidates(t, f)
        rng.shuffle(candidates)
        for var in candidates:
            if (t | f) >> var & 1:
                continue
            values = [True, False]
            rng.shuffle(values)
            for value in values:
                if budget is not None:
                    budget.tick()
                status, t2, f2 = prop.extend(t, f, var, value)
                if status == OPEN:
                    t, f = t2, f2
                    progress = True
                    break
    return t, f


def min_hitting_set(sets, budget=None):
    if not sets:
        return 0
    if any(s == 0 for s in sets):
        raise ValueError("cannot hit empty set")
    unique = sorted(set(sets), key=popcount)
    minimal = []
    for cand in unique:
        if not any(ex & cand == ex for ex in minimal):
            minimal.append(cand)

    def greedy(family):
        chosen = 0
        rem = list(family)
        while rem:
            counts = {}
            for s in rem:
                for e in iter_bits(s):
                    counts[e] = counts.get(e, 0) + 1
            best = max(counts, key=lambda e: (counts[e], -e))
            chosen |= 1 << best
            rem = [s for s in rem if not s >> best & 1]
        return chosen

    best_mask = greedy(minimal)
    best_size = popcount(best_mask)

    def packing_bound(family, forbidden):
        used, bound = 0, 0
        for s in sorted(family, key=lambda s: popcount(s & ~forbidden)):
            allowed = s & ~forbidden
            if not allowed & used:
                used |= allowed
                bound += 1
        return bound

    def recurse(chosen, size, forbidden, family):
        nonlocal best_mask, best_size
        if budget is not None:
            budget.tick()
        if not family:
            if size < best_size:
                best_mask, best_size = chosen, size
            return
        if size + packing_bound(family, forbidden) >= best_size:
            return
        pivot = min(family, key=lambda s: popcount(s & ~forbidden))
        options = pivot & ~forbidden
        if not options:
            return
        counts = {}
        for s in family:
            for e in iter_bits(s & options):
                counts[e] = counts.get(e, 0) + 1
        for e in sorted(counts, key=lambda e: -counts[e]):
            bit = 1 << e
            recurse(chosen | bit, size + 1, forbidden, [s for s in family if not s & bit])
            forbidden |= bit
            if size + 1 >= best_size:
                break

    recurse(0, 0, 0, minimal)
    return best_mask


def strong_backdoor(prop, budget=None, seed=0, seed_samples=24):
    """Min strong backdoor via implicit hitting sets.  Returns (size, mask)."""
    import random
    budget = _budget(budget)
    rng = random.Random(seed)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 0, 0
    universe = prop.active_mask(t0, f0)
    complements = []
    for _ in range(seed_samples):
        t, f = _extend_to_maximal_open(prop, t0, f0, rng, budget)
        c = universe & ~(t | f)
        if c:
            complements.append(c)
    while True:
        budget.tick()
        if not complements:
            # no OPEN maximal state with unassigned vars: empty backdoor suffices
            ok, witness = is_strong_backdoor(prop, [], budget, root=(t0, f0))
            if ok:
                return 0, 0
            t, f = _extend_to_maximal_open(prop, witness[0], witness[1], rng, budget)
            c = universe & ~(t | f)
            complements.append(c)
            continue
        candidate = min_hitting_set(complements, budget)
        ok, witness = is_strong_backdoor(prop, list(iter_bits(candidate)), budget, root=(t0, f0))
        if ok:
            return popcount(candidate), candidate
        t, f = _extend_to_maximal_open(prop, witness[0], witness[1], rng, budget)
        c = universe & ~(t | f)
        if not c or c & candidate:
            raise AssertionError("implicit hitting-set invariant violated")
        complements.append(c)


def strong_backdoor_bruteforce(prop, budget=None):
    budget = _budget(budget)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 0, 0
    universe = list(iter_bits(prop.active_mask(t0, f0)))
    for size in range(len(universe) + 1):
        for subset in itertools.combinations(universe, size):
            ok, _ = is_strong_backdoor(prop, list(subset), budget, root=(t0, f0))
            if ok:
                mask = 0
                for v in subset:
                    mask |= 1 << v
                return size, mask
    raise AssertionError("all active vars must be a strong backdoor")


def adaptive_depth(prop, budget=None, start=1):
    """Min depth of a decision tree whose leaves prop decides (SAT or CONFLICT)."""
    budget = _budget(budget)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 0
    achievable = {}
    refuted = {}

    def within(t, f, depth):
        key = (t, f)
        known = achievable.get(key)
        if known is not None and known <= depth:
            return True
        if refuted.get(key, -1) >= depth:
            return False
        if depth == 0:
            refuted[key] = 0
            return False
        for var in prop.branch_candidates(t, f):
            budget.tick()
            s0, t_0, f_0 = prop.extend(t, f, var, False)
            if s0 == OPEN and not within(t_0, f_0, depth - 1):
                continue
            budget.tick()
            s1, t_1, f_1 = prop.extend(t, f, var, True)
            if s1 == OPEN and not within(t_1, f_1, depth - 1):
                continue
            achievable[key] = depth
            return True
        refuted[key] = depth
        return False

    depth = max(1, start)
    while not within(t0, f0, depth):
        depth += 1
    return depth


# --------------------------------------------------------------------------- #
# Graphs (pure Python, no networkx)
# --------------------------------------------------------------------------- #
class Graph:
    """Simple undirected graph; nodes are hashable, edges are unordered pairs."""

    def __init__(self):
        self.adj = {}  # node -> set of neighbours

    def add_node(self, v):
        self.adj.setdefault(v, set())

    def add_edge(self, u, v):
        if u == v:
            raise ValueError("self-loops not allowed (Tseitin hypothesis)")
        self.add_node(u)
        self.add_node(v)
        self.adj[u].add(v)
        self.adj[v].add(u)

    @property
    def nodes(self):
        return list(self.adj)

    @property
    def edges(self):
        """Canonical sorted edge list, matching reference tseitin() ordering."""
        es = set()
        for u in self.adj:
            for v in self.adj[u]:
                es.add(tuple(sorted((u, v), key=repr)))
        return sorted(es, key=lambda e: (repr(e[0]), repr(e[1])))

    def degree(self, v):
        return len(self.adj[v])

    def neighbors(self, v):
        return self.adj[v]

    def num_nodes(self):
        return len(self.adj)

    def num_edges(self):
        return len(self.edges)

    def connected_components(self):
        seen = set()
        comps = []
        for start in self.adj:
            if start in seen:
                continue
            stack = [start]
            comp = []
            seen.add(start)
            while stack:
                x = stack.pop()
                comp.append(x)
                for y in self.adj[x]:
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
            comps.append(comp)
        return comps

    def is_connected(self):
        return len(self.connected_components()) == 1


def cyclomatic_number(g: Graph) -> int:
    return g.num_edges() - g.num_nodes() + len(g.connected_components())


def two_core_vertices(g: Graph) -> set:
    """Vertices of the 2-core: iteratively peel degree<=1 vertices."""
    deg = {v: g.degree(v) for v in g.nodes}
    alive = set(g.nodes)
    changed = True
    adj = {v: set(g.adj[v]) for v in g.nodes}
    while changed:
        changed = False
        for v in list(alive):
            if deg[v] <= 1:
                alive.discard(v)
                for u in adj[v]:
                    if u in alive:
                        deg[u] -= 1
                        adj[u].discard(v)
                adj[v] = set()
                changed = True
    return alive


# --------------------------------------------------------------------------- #
# Tseitin edge-deletion game (g_forest / g_edgeless) on edge-index bitmasks
# --------------------------------------------------------------------------- #
class EdgeGraph:
    def __init__(self, edges):
        self.edges = edges
        self.endpoints = edges  # list of (u, v)

    @property
    def full(self):
        return (1 << len(self.edges)) - 1

    def components(self, mask):
        parent = {}

        def find(x):
            parent.setdefault(x, x)
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i in iter_bits(mask):
            u, v = self.edges[i]
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
        groups = {}
        vcount = {}
        for i in iter_bits(mask):
            root = find(self.edges[i][0])
            groups[root] = groups.get(root, 0) | (1 << i)
        for vertex in list(parent):
            root = find(vertex)
            vcount[root] = vcount.get(root, 0) + 1
        return [(em, vcount[root]) for root, em in groups.items()]

    @staticmethod
    def is_acyclic(edge_mask, vertex_count):
        return popcount(edge_mask) == vertex_count - 1


def game_value(g: Graph, leaf="forest", budget=None):
    """Exact edge-deletion robber game value.

    leaf='forest'  -> adaptive UP depth of odd-charge pure Tseitin (= g_forest).
    leaf='edgeless'-> no-propagation / resolution depth (= g_edgeless).
    """
    if leaf not in ("forest", "edgeless"):
        raise ValueError
    if not g.is_connected():
        raise ValueError("graph must be connected")
    if g.num_edges() == 0:
        return 0
    budget = budget or Budget(8_000_000)
    eg = EdgeGraph(g.edges)
    from functools import lru_cache

    def is_leaf(em, vc):
        return eg.is_acyclic(em, vc) if leaf == "forest" else em == 0

    @lru_cache(maxsize=None)
    def value(edge_mask):
        budget.tick()
        best = popcount(edge_mask)
        for i in iter_bits(edge_mask):
            worst = 0
            for comp, vc in eg.components(edge_mask & ~(1 << i)):
                if not is_leaf(comp, vc):
                    worst = max(worst, value(comp))
                    if 1 + worst >= best:
                        break
            best = min(best, 1 + worst)
            if best == 1:
                break
        return best

    comps = eg.components(eg.full)
    mask, vc = comps[0]
    if is_leaf(mask, vc):
        return 0
    try:
        return value(mask)
    finally:
        value.cache_clear()


def g_forest(g: Graph, budget=None):
    return game_value(g, "forest", budget)


def g_edgeless(g: Graph, budget=None):
    return game_value(g, "edgeless", budget)
