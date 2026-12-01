"""Sound propagators ("cheap inference engines") on bitmask partial assignments.

A propagator maps a partial assignment ``(t, f)`` to ``(status, t', f')`` where
``(t', f')`` extends the input by literals it derived, and ``status`` is:

* ``CONFLICT`` - the propagator proved that no completion satisfies ``F``;
* ``SAT``      - the propagator proved that some completion satisfies ``F``;
* ``OPEN``     - undecided.

All propagators here are *sound* and *monotone*: once a partial assignment is
decided, every consistent or inconsistent extension of it is decided too.  The
search procedures in :mod:`decisive_sat.measures` rely on monotonicity for
pruning; ``tests/test_core.py::test_propagators_are_sound_and_monotone`` checks it
empirically.

Which propagator is used is the whole ballgame: with an omniscient
propagator every formula needs zero decisions, and with no propagation at all
decision counts become resolution-style quantities.  The classes below span
that range for experiments.
"""

from __future__ import annotations

import logging
from collections import defaultdict
from typing import Iterable

import numpy as np

from decisive_sat.cnf import CNF, iter_bits, popcount

LOGGER = logging.getLogger(__name__)

CONFLICT = 0
OPEN = 1
SAT = 2

STATUS_NAMES = {CONFLICT: "CONFLICT", OPEN: "OPEN", SAT: "SAT"}

State = tuple[int, int, int]


class CompiledCNF:
    """Bitmask compilation of a :class:`CNF` with literal occurrence lists."""

    def __init__(self, cnf: CNF) -> None:
        self.cnf = cnf
        self.n = cnf.num_vars
        self.pos: list[int] = []
        self.neg: list[int] = []
        occ_pos: list[list[int]] = [[] for _ in range(self.n)]
        occ_neg: list[list[int]] = [[] for _ in range(self.n)]
        self.unit_clauses: list[int] = []
        self.has_empty = False
        used = 0
        for index, clause in enumerate(cnf.clauses):
            pos_mask = 0
            neg_mask = 0
            for lit in clause:
                var = abs(lit) - 1
                if lit > 0:
                    pos_mask |= 1 << var
                    occ_pos[var].append(index)
                else:
                    neg_mask |= 1 << var
                    occ_neg[var].append(index)
            self.pos.append(pos_mask)
            self.neg.append(neg_mask)
            used |= pos_mask | neg_mask
            if not clause:
                self.has_empty = True
            elif len(clause) == 1:
                self.unit_clauses.append(index)
        self.occ_pos = [tuple(items) for items in occ_pos]
        self.occ_neg = [tuple(items) for items in occ_neg]
        self.used_mask = used
        self.pairs = list(zip(self.pos, self.neg))

    def unsatisfied_clauses(self, t: int, f: int) -> Iterable[int]:
        """Yield indices of clauses not satisfied by ``(t, f)``."""
        for index, (pos_mask, neg_mask) in enumerate(self.pairs):
            if not (pos_mask & t or neg_mask & f):
                yield index

    def all_satisfied(self, t: int, f: int) -> bool:
        """Return ``True`` iff every clause has a true literal under ``(t, f)``."""
        for pos_mask, neg_mask in self.pairs:
            if not (pos_mask & t or neg_mask & f):
                return False
        return True

    def branch_candidates(self, t: int, f: int) -> list[int]:
        """Unassigned variables occurring in unsatisfied clauses, most frequent first.

        Branching on any other variable cannot change the residual formula, so
        exact searches may restrict themselves to this list without loss.
        """
        assigned = t | f
        counts: dict[int, int] = defaultdict(int)
        for pos_mask, neg_mask in self.pairs:
            if pos_mask & t or neg_mask & f:
                continue
            for var in iter_bits((pos_mask | neg_mask) & ~assigned):
                counts[var] += 1
        return sorted(counts, key=lambda var: (-counts[var], var))

    def active_mask(self, t: int, f: int) -> int:
        """Bitmask of unassigned variables that occur in unsatisfied clauses."""
        assigned = t | f
        mask = 0
        for pos_mask, neg_mask in self.pairs:
            if not (pos_mask & t or neg_mask & f):
                mask |= pos_mask | neg_mask
        return mask & ~assigned


class Propagator:
    """Interface shared by all propagators."""

    name = "abstract"

    def __init__(self, compiled: CompiledCNF) -> None:
        self.cc = compiled
        self.calls = 0

    def closure(self, t: int, f: int) -> State:
        """Propagate from an arbitrary partial assignment."""
        raise NotImplementedError

    def extend(self, t: int, f: int, var: int, value: bool) -> State:
        """Propagate after adding ``var := value`` to an OPEN closed state."""
        bit = 1 << var
        if (t | f) & bit:
            if bool(t & bit) == value:
                return self.closure(t, f)
            return CONFLICT, t, f
        if value:
            return self.closure(t | bit, f)
        return self.closure(t, f | bit)

    def branch_candidates(self, t: int, f: int) -> list[int]:
        """Variables worth branching on in state ``(t, f)``."""
        return self.cc.branch_candidates(t, f)

    def active_mask(self, t: int, f: int) -> int:
        """Bitmask version of :meth:`branch_candidates`."""
        return self.cc.active_mask(t, f)


def _unit_propagate(cc: CompiledCNF, t: int, f: int, pending: list[int]) -> State:
    """Queue-based unit propagation; ``pending`` holds clauses to (re)inspect."""
    pos = cc.pos
    neg = cc.neg
    occ_pos = cc.occ_pos
    occ_neg = cc.occ_neg
    stack = pending
    while stack:
        index = stack.pop()
        pos_mask = pos[index]
        neg_mask = neg[index]
        if pos_mask & t or neg_mask & f:
            continue
        assigned = t | f
        free_pos = pos_mask & ~assigned
        free_neg = neg_mask & ~assigned
        if free_pos:
            if free_neg or free_pos & (free_pos - 1):
                continue
            t |= free_pos
            stack.extend(occ_neg[free_pos.bit_length() - 1])
        elif free_neg:
            if free_neg & (free_neg - 1):
                continue
            f |= free_neg
            stack.extend(occ_pos[free_neg.bit_length() - 1])
        else:
            return CONFLICT, t, f
    if cc.all_satisfied(t, f):
        return SAT, t, f
    return OPEN, t, f


class NoPropagation(Propagator):
    """Decides only when a clause is falsified or every clause is satisfied.

    With this propagator, adaptive decision depth on an UNSAT formula is the
    decision-tree depth of the falsified-clause search problem, i.e. resolution
    depth.
    """

    name = "none"

    def closure(self, t: int, f: int) -> State:
        self.calls += 1
        if t & f:
            return CONFLICT, t, f
        assigned = t | f
        all_satisfied = True
        for pos_mask, neg_mask in self.cc.pairs:
            if pos_mask & t or neg_mask & f:
                continue
            if not ((pos_mask | neg_mask) & ~assigned):
                return CONFLICT, t, f
            all_satisfied = False
        return (SAT if all_satisfied else OPEN), t, f


class UnitPropagation(Propagator):
    """Standard unit propagation (the propagation engine of DPLL/CDCL solvers)."""

    name = "up"

    def closure(self, t: int, f: int) -> State:
        self.calls += 1
        cc = self.cc
        if cc.has_empty or t & f:
            return CONFLICT, t, f
        pending = list(cc.unit_clauses)
        for var in iter_bits(t):
            pending.extend(cc.occ_neg[var])
        for var in iter_bits(f):
            pending.extend(cc.occ_pos[var])
        return _unit_propagate(cc, t, f, pending)

    def extend(self, t: int, f: int, var: int, value: bool) -> State:
        self.calls += 1
        bit = 1 << var
        if (t | f) & bit:
            if bool(t & bit) == value:
                return self.closure(t, f)
            return CONFLICT, t, f
        if value:
            return _unit_propagate(self.cc, t | bit, f, list(self.cc.occ_neg[var]))
        return _unit_propagate(self.cc, t, f | bit, list(self.cc.occ_pos[var]))


class FailedLiteralPropagation(Propagator):
    """Unit propagation plus failed-literal probing to a fixpoint.

    If assigning literal ``l`` makes unit propagation conflict, ``not l`` is
    implied and added.  Strictly stronger than unit propagation.
    """

    name = "failed-literal"

    def __init__(self, compiled: CompiledCNF) -> None:
        super().__init__(compiled)
        self.up = UnitPropagation(compiled)

    def _probe(self, status: int, t: int, f: int) -> State:
        up = self.up
        changed = True
        while status == OPEN and changed:
            changed = False
            for var in iter_bits(self.cc.active_mask(t, f)):
                if (t | f) >> var & 1:
                    continue
                for value in (True, False):
                    probe_status, _, _ = up.extend(t, f, var, value)
                    if probe_status == CONFLICT:
                        status, t, f = up.extend(t, f, var, not value)
                        changed = True
                        break
                if status != OPEN:
                    return status, t, f
        return status, t, f

    def closure(self, t: int, f: int) -> State:
        self.calls += 1
        status, t, f = self.up.closure(t, f)
        return self._probe(status, t, f)

    def extend(self, t: int, f: int, var: int, value: bool) -> State:
        self.calls += 1
        status, t, f = self.up.extend(t, f, var, value)
        return self._probe(status, t, f)


def detect_xor_constraints(cnf: CNF) -> tuple[list[tuple[int, int]], list[bool]]:
    """Recover XOR constraints that are encoded directly as CNF.

    A parity constraint ``x_1 + ... + x_k = c (mod 2)`` is encoded by the
    ``2^(k-1)`` clauses forbidding the assignments of parity ``1 - c``.  Every
    such forbidden assignment ``a`` yields the clause with ``#negative literals
    = |a|``.  We group clauses by variable set and accept each complete parity
    class as one constraint.

    Returns:
        ``(xors, is_xor_clause)`` where ``xors`` holds ``(variable_mask, parity)``
        pairs and ``is_xor_clause[i]`` marks clauses covered by a constraint.
    """
    groups: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for index, clause in enumerate(cnf.clauses):
        if clause:
            groups[tuple(sorted(abs(lit) for lit in clause))].append(index)
    xors: list[tuple[int, int]] = []
    is_xor = [False] * cnf.num_clauses
    for variables, indices in groups.items():
        width = len(variables)
        by_parity: dict[int, list[int]] = defaultdict(list)
        for index in indices:
            negatives = sum(1 for lit in cnf.clauses[index] if lit < 0)
            by_parity[negatives % 2].append(index)
        mask = 0
        for var in variables:
            mask |= 1 << (var - 1)
        for negative_parity, members in by_parity.items():
            if len(members) == 1 << (width - 1):
                xors.append((mask, 1 - negative_parity))
                for index in members:
                    is_xor[index] = True
    return xors, is_xor


class GaussUnitPropagation(Propagator):
    """Unit propagation interleaved with Gaussian elimination over GF(2).

    XOR constraints are recovered from the CNF with
    :func:`detect_xor_constraints`.  The state is declared ``SAT`` when every
    non-XOR clause is satisfied and the residual linear system is consistent
    (any solution of the system then satisfies all XOR clauses).  This mimics
    the XOR reasoning of solvers such as CryptoMiniSat.
    """

    name = "up+gauss"

    def __init__(self, compiled: CompiledCNF) -> None:
        super().__init__(compiled)
        self.up = UnitPropagation(compiled)
        self.xors, self.is_xor_clause = detect_xor_constraints(compiled.cnf)
        self.plain_pairs = [
            pair for pair, is_xor in zip(compiled.pairs, self.is_xor_clause) if not is_xor
        ]

    def _gauss(self, status: int, t: int, f: int) -> State:
        while status == OPEN:
            assigned = t | f
            basis: dict[int, list[int]] = {}
            for mask, parity in self.xors:
                row_mask = mask & ~assigned
                row_parity = parity ^ (popcount(mask & t) & 1)
                while row_mask:
                    pivot = row_mask.bit_length() - 1
                    if pivot in basis:
                        other_mask, other_parity = basis[pivot]
                        row_mask ^= other_mask
                        row_parity ^= other_parity
                    else:
                        basis[pivot] = [row_mask, row_parity]
                        break
                if not row_mask and row_parity:
                    return CONFLICT, t, f
            for pivot in sorted(basis):
                row = basis[pivot]
                for other_pivot, other in basis.items():
                    if other_pivot > pivot and other[0] >> pivot & 1:
                        other[0] ^= row[0]
                        other[1] ^= row[1]
            new_t = t
            new_f = f
            for pivot, (row_mask, row_parity) in basis.items():
                if row_mask == 1 << pivot:
                    if row_parity:
                        new_t |= row_mask
                    else:
                        new_f |= row_mask
            if new_t == t and new_f == f:
                break
            status, t, f = self.up.closure(new_t, new_f)
        if status == OPEN:
            for pos_mask, neg_mask in self.plain_pairs:
                if not (pos_mask & t or neg_mask & f):
                    return OPEN, t, f
            return SAT, t, f
        return status, t, f

    def closure(self, t: int, f: int) -> State:
        self.calls += 1
        status, t, f = self.up.closure(t, f)
        return self._gauss(status, t, f)

    def extend(self, t: int, f: int, var: int, value: bool) -> State:
        self.calls += 1
        status, t, f = self.up.extend(t, f, var, value)
        return self._gauss(status, t, f)


class SemanticConstant(Propagator):
    """Oracle that decides exactly when the residual function is constant.

    ``CONFLICT`` iff no completion is a model; ``SAT`` iff *every* completion
    is a model (the partial assignment is an implicant).  Adaptive depth with
    this oracle is the ordinary decision-tree complexity ``D(f_F)`` of
    evaluating ``F``; it is *not* a measure of deciding satisfiability.
    """

    name = "semantic-constant"

    def __init__(self, compiled: CompiledCNF, model_array: np.ndarray) -> None:
        super().__init__(compiled)
        self.models = np.asarray(model_array, dtype=np.int64)
        self.all_vars = (1 << compiled.n) - 1

    def closure(self, t: int, f: int) -> State:
        self.calls += 1
        if t & f:
            return CONFLICT, t, f
        assigned = t | f
        count = int(np.count_nonzero((self.models & assigned) == t)) if self.models.size else 0
        if count == 0:
            return CONFLICT, t, f
        if count == 1 << (self.cc.n - popcount(assigned)):
            return SAT, t, f
        return OPEN, t, f

    def branch_candidates(self, t: int, f: int) -> list[int]:
        return list(iter_bits(self.all_vars & ~(t | f)))

    def active_mask(self, t: int, f: int) -> int:
        return self.all_vars & ~(t | f)


PROPAGATORS = {
    NoPropagation.name: NoPropagation,
    UnitPropagation.name: UnitPropagation,
    FailedLiteralPropagation.name: FailedLiteralPropagation,
    GaussUnitPropagation.name: GaussUnitPropagation,
}


def make_propagator(name: str, cnf: CNF, compiled: CompiledCNF | None = None) -> Propagator:
    """Instantiate a propagator by name (``none``, ``up``, ``failed-literal``, ``up+gauss``)."""
    try:
        cls = PROPAGATORS[name]
    except KeyError as exc:
        raise ValueError(f"unknown propagator {name!r}; choose from {sorted(PROPAGATORS)}") from exc
    return cls(compiled or CompiledCNF(cnf))
