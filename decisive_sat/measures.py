"""Exact search for decisive-information measures relative to a propagator ``P``.

Definitions (``B`` ranges over sets of variables, ``tau`` over assignments to ``B``):

``weak_backdoor``     min |B| such that SOME ``tau`` makes ``P`` report SAT.
                      Defined only for satisfiable formulas.  (Certification.)
``strong_backdoor``   min |B| such that EVERY ``tau`` makes ``P`` report SAT or
                      CONFLICT.  For UNSAT formulas all leaves are conflicts, so
                      this is a refutation measure.  (Williams-Gomes-Selman.)
``adaptive_depth``    min depth of a decision tree whose leaves are decided by
                      ``P``; the variable queried may depend on earlier answers.
``min_tree_leaves``   min number of leaves of such a tree (a proof-size proxy).

For sound, monotone ``P`` and satisfiable ``F``:
``weak <= adaptive_depth <= strong``; for unsatisfiable ``F``:
``adaptive_depth <= strong``.
"""

from __future__ import annotations

import itertools
import logging
import random
from dataclasses import dataclass

from decisive_sat.cnf import iter_bits, popcount
from decisive_sat.propagation import CONFLICT, OPEN, SAT, Propagator

LOGGER = logging.getLogger(__name__)


class BudgetExceeded(RuntimeError):
    """Raised when an exact search exceeds its node budget."""


@dataclass
class Budget:
    """A simple node counter shared by the recursive searches."""

    limit: int = 2_000_000
    used: int = 0

    def tick(self, amount: int = 1) -> None:
        """Consume ``amount`` units, raising :class:`BudgetExceeded` past the limit."""
        self.used += amount
        if self.used > self.limit:
            raise BudgetExceeded(f"budget of {self.limit} nodes exceeded")


def _budget(budget: Budget | None) -> Budget:
    return budget if budget is not None else Budget()


def weak_backdoor(prop: Propagator, budget: Budget | None = None) -> tuple[int, tuple[int, int]] | None:
    """Minimum number of decisions after which ``prop`` reports SAT.

    Breadth-first search over propagation-closed states (states reached by the
    same decision *set* coincide, so each set is explored once).

    Returns:
        ``(k, (t, f))`` with the decision literals of an optimal witness, or
        ``None`` if the formula is unsatisfiable (no SAT leaf is reachable).
    """
    budget = _budget(budget)
    status, t0, f0 = prop.closure(0, 0)
    if status == SAT:
        return 0, (0, 0)
    if status == CONFLICT:
        return None
    frontier: dict[tuple[int, int], tuple[int, int]] = {(t0, f0): (0, 0)}
    seen = {(t0, f0)}
    depth = 0
    while frontier:
        depth += 1
        next_frontier: dict[tuple[int, int], tuple[int, int]] = {}
        for (t, f), (dec_t, dec_f) in frontier.items():
            for var in prop.branch_candidates(t, f):
                bit = 1 << var
                for value in (True, False):
                    budget.tick()
                    status, t2, f2 = prop.extend(t, f, var, value)
                    decisions = (dec_t | bit, dec_f) if value else (dec_t, dec_f | bit)
                    if status == SAT:
                        return depth, decisions
                    if status == OPEN and (t2, f2) not in seen:
                        seen.add((t2, f2))
                        next_frontier[(t2, f2)] = decisions
        frontier = next_frontier
    return None


def is_strong_backdoor(
    prop: Propagator,
    variables: list[int],
    budget: Budget | None = None,
    root: tuple[int, int] | None = None,
) -> tuple[bool, tuple[int, int] | None]:
    """Check whether every assignment to ``variables`` is decided by ``prop``.

    Depth-first search assigning ``variables`` in order.  Decided nodes are
    pruned (valid for monotone propagators); variables already fixed by
    propagation are skipped, because the opposite value would contradict a
    derived literal and hence be a conflict.

    Returns:
        ``(True, None)`` or ``(False, (t, f))`` with an OPEN closed state in
        which all of ``variables`` are assigned.
    """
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


def _extend_to_maximal_open(
    prop: Propagator, t: int, f: int, rng: random.Random, budget: Budget | None = None
) -> tuple[int, int]:
    """Greedily add decisions while staying OPEN; returns a maximal OPEN state."""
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


def min_hitting_set(sets: list[int], budget: Budget | None = None) -> int:
    """Exact minimum hitting set of a family of non-empty bitmasks (branch and bound)."""
    if not sets:
        return 0
    if any(s == 0 for s in sets):
        raise ValueError("cannot hit an empty set")
    unique = sorted(set(sets), key=popcount)
    minimal: list[int] = []
    for candidate in unique:
        if not any(existing & candidate == existing for existing in minimal):
            minimal.append(candidate)

    def greedy(family: list[int]) -> int:
        chosen = 0
        remaining = list(family)
        while remaining:
            counts: dict[int, int] = {}
            for s in remaining:
                for element in iter_bits(s):
                    counts[element] = counts.get(element, 0) + 1
            best = max(counts, key=lambda element: (counts[element], -element))
            chosen |= 1 << best
            remaining = [s for s in remaining if not s >> best & 1]
        return chosen

    best_mask = greedy(minimal)
    best_size = popcount(best_mask)

    def packing_bound(family: list[int], forbidden: int) -> int:
        used = 0
        bound = 0
        for s in sorted(family, key=lambda s: popcount(s & ~forbidden)):
            allowed = s & ~forbidden
            if not allowed & used:
                used |= allowed
                bound += 1
        return bound

    def recurse(chosen: int, size: int, forbidden: int, family: list[int]) -> None:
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
        counts: dict[int, int] = {}
        for s in family:
            for element in iter_bits(s & options):
                counts[element] = counts.get(element, 0) + 1
        for element in sorted(counts, key=lambda element: -counts[element]):
            bit = 1 << element
            recurse(chosen | bit, size + 1, forbidden, [s for s in family if not s & bit])
            forbidden |= bit
            if size + 1 >= best_size:
                break

    recurse(0, 0, 0, minimal)
    return best_mask


def strong_backdoor(
    prop: Propagator,
    budget: Budget | None = None,
    seed: int = 0,
    seed_samples: int = 16,
) -> tuple[int, int]:
    """Minimum strong backdoor via implicit hitting sets.

    If ``sigma`` is an OPEN propagation-closed state assigning the variable set
    ``X``, then every subset of ``X`` fails to be a strong backdoor (its
    restriction of ``sigma`` is still OPEN by monotonicity).  Hence every strong
    backdoor must hit the complement of ``X``.  We alternate between computing a
    minimum hitting set of the collected complements and checking it; a
    failing check yields a new complement not hit by the candidate, so the
    loop terminates, and the first candidate that passes is optimal.

    Returns:
        ``(size, variable_mask)``.
    """
    budget = _budget(budget)
    rng = random.Random(seed)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 0, 0
    universe = prop.active_mask(t0, f0)
    complements: list[int] = []
    for _ in range(seed_samples):
        t, f = _extend_to_maximal_open(prop, t0, f0, rng, budget)
        complement = universe & ~(t | f)
        if complement:
            complements.append(complement)
    while True:
        budget.tick()
        candidate = min_hitting_set(complements, budget)
        ok, witness = is_strong_backdoor(prop, list(iter_bits(candidate)), budget, root=(t0, f0))
        if ok:
            return popcount(candidate), candidate
        assert witness is not None
        t, f = _extend_to_maximal_open(prop, witness[0], witness[1], rng, budget)
        complement = universe & ~(t | f)
        if not complement or complement & candidate:
            raise AssertionError("implicit hitting set invariant violated")
        complements.append(complement)


def strong_backdoor_bruteforce(prop: Propagator, budget: Budget | None = None) -> tuple[int, int]:
    """Reference implementation: try all variable subsets in order of size."""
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
                for var in subset:
                    mask |= 1 << var
                return size, mask
    raise AssertionError("the set of all active variables must be a strong backdoor")


def weak_backdoor_bruteforce(prop: Propagator) -> int | None:
    """Reference implementation of :func:`weak_backdoor` by subset enumeration."""
    status, t0, f0 = prop.closure(0, 0)
    if status == SAT:
        return 0
    if status == CONFLICT:
        return None
    universe = list(iter_bits(prop.active_mask(t0, f0)))
    for size in range(1, len(universe) + 1):
        for subset in itertools.combinations(universe, size):
            for values in itertools.product((False, True), repeat=size):
                t, f = t0, f0
                if any((t | f) >> var & 1 for var in subset):
                    continue
                for var, value in zip(subset, values):
                    if value:
                        t |= 1 << var
                    else:
                        f |= 1 << var
                if prop.closure(t, f)[0] == SAT:
                    return size
    return None


def adaptive_depth(
    prop: Propagator,
    budget: Budget | None = None,
    start: int = 1,
) -> int:
    """Minimum depth of a decision tree whose leaves are decided by ``prop``.

    Iterative deepening with memoisation of proven lower/upper bounds per
    propagation-closed state.
    """
    budget = _budget(budget)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 0
    achievable: dict[tuple[int, int], int] = {}
    refuted: dict[tuple[int, int], int] = {}

    def within(t: int, f: int, depth: int) -> bool:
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
            status0, t_0, f_0 = prop.extend(t, f, var, False)
            if status0 == OPEN and not within(t_0, f_0, depth - 1):
                continue
            budget.tick()
            status1, t_1, f_1 = prop.extend(t, f, var, True)
            if status1 == OPEN and not within(t_1, f_1, depth - 1):
                continue
            achievable[key] = depth
            return True
        refuted[key] = depth
        return False

    depth = max(1, start)
    while not within(t0, f0, depth):
        depth += 1
    return depth


def min_tree_leaves(prop: Propagator, budget: Budget | None = None) -> int:
    """Minimum number of leaves of a decision tree whose leaves ``prop`` decides."""
    budget = _budget(budget)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 1
    memo: dict[tuple[int, int], int] = {}

    def leaves(t: int, f: int) -> int:
        key = (t, f)
        cached = memo.get(key)
        if cached is not None:
            return cached
        best = 1 << 62
        for var in prop.branch_candidates(t, f):
            budget.tick()
            status0, t_0, f_0 = prop.extend(t, f, var, False)
            left = 1 if status0 != OPEN else leaves(t_0, f_0)
            if left + 1 >= best:
                continue
            budget.tick()
            status1, t_1, f_1 = prop.extend(t, f, var, True)
            right = 1 if status1 != OPEN else leaves(t_1, f_1)
            best = min(best, left + right)
            if best == 2:
                break
        memo[key] = best
        return best

    return leaves(t0, f0)


def decision_count_profile(prop: Propagator, samples: int, fraction: float, seed: int = 0) -> float:
    """Fraction of random partial assignments of a given size that ``prop`` decides."""
    rng = random.Random(seed)
    status, t0, f0 = prop.closure(0, 0)
    if status != OPEN:
        return 1.0
    universe = list(iter_bits(prop.active_mask(t0, f0)))
    if not universe:
        return 1.0
    size = max(0, min(len(universe), round(fraction * len(universe))))
    decided = 0
    for _ in range(samples):
        t, f = t0, f0
        for var in rng.sample(universe, size):
            if rng.random() < 0.5:
                t |= 1 << var
            else:
                f |= 1 << var
        if prop.closure(t, f)[0] != OPEN:
            decided += 1
    return decided / samples
