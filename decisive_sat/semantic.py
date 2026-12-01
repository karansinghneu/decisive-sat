"""Semantic (propagator-free) quantities computed exhaustively for small formulas.

These are included mainly to *contrast* with decision measures:

* ``min_implicant``: smallest partial assignment all of whose completions are
  models (a minimum 1-certificate).  It certifies SAT for an *evaluation*
  verifier, and is undefined for UNSAT formulas.
* ``decision_tree_depth`` / ``certificate_complexity`` / ``sensitivity``:
  classical query measures of *evaluating* ``f_F`` on an unknown input.  For
  every UNSAT formula ``f_F`` is constant 0, so all of them are 0 - they say
  nothing about how hard it is to *prove* unsatisfiability.
* ``backbone`` / ``independent_support``: solution-space structure.
"""

from __future__ import annotations

import itertools
import math
from functools import lru_cache

import numpy as np

from decisive_sat.cnf import CNF, iter_bits, popcount

MAX_EVALUATION_VARS = 12


def model_count(model_array: np.ndarray) -> int:
    """Number of models."""
    return int(model_array.size)


def backbone(model_array: np.ndarray, num_vars: int) -> list[int]:
    """Signed literals true in every model (empty for UNSAT formulas)."""
    if model_array.size == 0:
        return []
    literals = []
    for var in range(num_vars):
        column = (model_array >> var) & 1
        if not column.any():
            literals.append(-(var + 1))
        elif column.all():
            literals.append(var + 1)
    return literals


def independent_support(model_array: np.ndarray, num_vars: int, max_vars: int = 18) -> int | None:
    """Minimum size of a variable set whose values determine the whole model.

    A set ``S`` is an independent support iff projecting the model set onto
    ``S`` is injective.  Returns ``None`` when ``num_vars > max_vars``.
    """
    count = int(model_array.size)
    if count <= 1:
        return 0
    if num_vars > max_vars:
        return None
    varying = [var for var in range(num_vars) if 0 < int(((model_array >> var) & 1).sum()) < count]
    lower = max(1, math.ceil(math.log2(count)))
    for size in range(lower, len(varying) + 1):
        for subset in itertools.combinations(varying, size):
            mask = 0
            for var in subset:
                mask |= 1 << var
            if np.unique(model_array & mask).size == count:
                return size
    return len(varying)


def min_implicant(cnf: CNF) -> int | None:
    """Minimum number of literals in an implicant (``None`` if UNSAT).

    For a CNF (without tautologies), a partial assignment is an implicant iff
    it satisfies every clause, so this is a minimum *consistent* hitting set of
    the clauses by literals, found by branch and bound.
    """
    clauses = []
    for clause in cnf.clauses:
        pos_mask = 0
        neg_mask = 0
        for lit in clause:
            if lit > 0:
                pos_mask |= 1 << (lit - 1)
            else:
                neg_mask |= 1 << (-lit - 1)
        clauses.append((pos_mask, neg_mask))
    if any(p == 0 and q == 0 for p, q in clauses):
        return None
    best = [cnf.num_vars + 1]

    def lower_bound(open_clauses: list[tuple[int, int]], t: int, f: int) -> int:
        used_pos = 0
        used_neg = 0
        bound = 0
        for p, q in sorted(open_clauses, key=lambda c: popcount(c[0] & ~f) + popcount(c[1] & ~t)):
            avail_p = p & ~f
            avail_q = q & ~t
            if not (avail_p & used_pos or avail_q & used_neg):
                used_pos |= avail_p
                used_neg |= avail_q
                bound += 1
        return bound

    def recurse(t: int, f: int, size: int) -> None:
        open_clauses = [(p, q) for p, q in clauses if not (p & t or q & f)]
        if not open_clauses:
            best[0] = min(best[0], size)
            return
        if size + lower_bound(open_clauses, t, f) >= best[0]:
            return
        pivot = min(open_clauses, key=lambda c: popcount(c[0] & ~f) + popcount(c[1] & ~t))
        options = [(var, True) for var in iter_bits(pivot[0] & ~f)]
        options += [(var, False) for var in iter_bits(pivot[1] & ~t)]
        for var, value in options:
            if value:
                recurse(t | (1 << var), f, size + 1)
            else:
                recurse(t, f | (1 << var), size + 1)

    recurse(0, 0, 0)
    return best[0] if best[0] <= cnf.num_vars else None


def _check_size(num_vars: int) -> None:
    if num_vars > MAX_EVALUATION_VARS:
        raise ValueError(f"evaluation measures need n <= {MAX_EVALUATION_VARS}, got {num_vars}")


def decision_tree_depth(table: np.ndarray, num_vars: int) -> int:
    """Deterministic decision-tree complexity ``D(f)`` of a truth table."""
    _check_size(num_vars)
    full = (1 << num_vars) - 1
    values = [bool(x) for x in table.tolist()]

    @lru_cache(maxsize=None)
    def ones(fixed: int, bits: int) -> int:
        if fixed == full:
            return 1 if values[bits] else 0
        free = full & ~fixed
        var = (free & -free).bit_length() - 1
        return ones(fixed | 1 << var, bits) + ones(fixed | 1 << var, bits | 1 << var)

    @lru_cache(maxsize=None)
    def depth(fixed: int, bits: int) -> int:
        count = ones(fixed, bits)
        size = 1 << (num_vars - popcount(fixed))
        if count == 0 or count == size:
            return 0
        best = num_vars
        for var in iter_bits(full & ~fixed):
            candidate = 1 + max(depth(fixed | 1 << var, bits), depth(fixed | 1 << var, bits | 1 << var))
            if candidate < best:
                best = candidate
        return best

    result = depth(0, 0)
    ones.cache_clear()
    depth.cache_clear()
    return result


def certificate_profile(table: np.ndarray, num_vars: int) -> tuple[int, int, int, int]:
    """Return ``(C(f), C0(f), C1(f), C_min(f))`` for a truth table.

    ``C(f, x)`` is the minimum number of coordinates of ``x`` that force
    ``f(x)``; ``C(f)`` is its maximum over ``x`` and ``C_min`` its minimum.
    ``C0``/``C1`` are maxima over inputs with ``f(x) = 0`` / ``1`` (``-1`` if none).
    """
    _check_size(num_vars)
    size = 1 << num_vars
    points = np.arange(size, dtype=np.int64)
    f_values = table.astype(np.int64)
    best = np.full(size, num_vars, dtype=np.int64)
    for mask in range(size):
        width = popcount(mask)
        keys = points & mask
        group_ones = np.bincount(keys, weights=f_values, minlength=size)
        group_size = 1 << (num_vars - width)
        ones_at_point = group_ones[keys]
        constant = (ones_at_point == 0) | (ones_at_point == group_size)
        best = np.where(constant & (best > width), width, best)
    zero_points = best[~table]
    one_points = best[table]
    c0 = int(zero_points.max()) if zero_points.size else -1
    c1 = int(one_points.max()) if one_points.size else -1
    return int(best.max()), c0, c1, int(best.min())


def sensitivity(table: np.ndarray, num_vars: int) -> int:
    """Maximum number of single-bit flips that change ``f`` at some input."""
    _check_size(num_vars)
    points = np.arange(1 << num_vars, dtype=np.int64)
    sensitive = np.zeros(1 << num_vars, dtype=np.int64)
    for var in range(num_vars):
        sensitive += table != table[points ^ (1 << var)]
    return int(sensitive.max())
