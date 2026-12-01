"""Adversarial search for formulas with identical statistics but different K.

The moves below preserve, exactly:

* the unsigned variable-clause incidence graph (hence the primal graph,
  every degree, width, connectivity and treewidth statistic);
* every variable's (positive, negative) occurrence counts;
* with ``strict=True`` also every clause's number of negative literals.

So any predictor that only looks at these statistics must give the same
answer for every formula reachable by the moves.
"""

from __future__ import annotations

import logging
import random
from collections import defaultdict
from dataclasses import dataclass
from typing import Callable

from decisive_sat.cnf import CNF
from decisive_sat.features import feature_signature

LOGGER = logging.getLogger(__name__)


def sign_swap(cnf: CNF, rng: random.Random, strict: bool = True, attempts: int = 200) -> CNF | None:
    """Apply one random statistic-preserving sign move, or return ``None``.

    Non-strict move: pick a variable ``u`` occurring positively in clause
    ``C1`` and negatively in ``C2`` and swap those two signs.  Strict move:
    additionally flip a second shared variable ``v`` with opposite signs, so
    each clause keeps its number of negative literals.
    """
    clauses = [list(clause) for clause in cnf.clauses]
    occurrences: dict[int, list[int]] = defaultdict(list)
    for index, clause in enumerate(clauses):
        for lit in clause:
            occurrences[abs(lit)].append(index)
    variables = [v for v, occ in occurrences.items() if len(occ) >= 2]
    if not variables:
        return None
    existing = set(tuple(sorted(c, key=abs)) for c in clauses)
    for _ in range(attempts):
        u = rng.choice(variables)
        c1, c2 = rng.sample(occurrences[u], 2)
        s1 = 1 if u in clauses[c1] else -1
        s2 = 1 if u in clauses[c2] else -1
        if s1 == s2:
            continue
        new1 = [-lit if abs(lit) == u else lit for lit in clauses[c1]]
        new2 = [-lit if abs(lit) == u else lit for lit in clauses[c2]]
        if strict:
            shared = [
                abs(lit)
                for lit in clauses[c1]
                if abs(lit) != u and any(abs(other) == abs(lit) for other in clauses[c2])
            ]
            candidates = []
            for v in shared:
                t1 = 1 if v in clauses[c1] else -1
                t2 = 1 if v in clauses[c2] else -1
                if t1 != t2 and t1 != s1:
                    candidates.append(v)
            if not candidates:
                continue
            v = rng.choice(candidates)
            new1 = [-lit if abs(lit) == v else lit for lit in new1]
            new2 = [-lit if abs(lit) == v else lit for lit in new2]
        key1 = tuple(sorted(new1, key=abs))
        key2 = tuple(sorted(new2, key=abs))
        if key1 in existing or key2 in existing or key1 == key2:
            continue
        clauses[c1] = new1
        clauses[c2] = new2
        result = CNF.build(cnf.num_vars, clauses, cnf.name, cnf.meta)
        if result.num_clauses != cnf.num_clauses:
            clauses[c1], clauses[c2] = list(cnf.clauses[c1]), list(cnf.clauses[c2])
            continue
        return result
    return None


@dataclass
class ClimbResult:
    """Outcome of a statistic-preserving hill climb."""

    best: CNF
    best_value: float
    start_value: float
    evaluations: int
    trajectory: list[float]


def hill_climb(
    start: CNF,
    objective: Callable[[CNF], float | None],
    rng: random.Random,
    steps: int = 200,
    maximize: bool = True,
    strict: bool = True,
    restarts_every: int = 60,
) -> ClimbResult:
    """Stochastic hill climbing over sign moves, keeping all statistics fixed.

    ``objective`` may return ``None`` (e.g. budget exhausted) to reject a move.
    Sideways moves are accepted to cross plateaus.
    """
    signature = feature_signature(start)
    sign = 1.0 if maximize else -1.0
    current = start
    start_value = objective(start)
    if start_value is None:
        raise ValueError("objective undefined on the start formula")
    current_value = start_value
    best, best_value = current, current_value
    trajectory = [current_value]
    evaluations = 1
    since_improvement = 0
    for _ in range(steps):
        candidate = sign_swap(current, rng, strict=strict)
        if candidate is None:
            break
        if feature_signature(candidate) != signature:
            raise AssertionError("sign move changed the statistics signature")
        value = objective(candidate)
        evaluations += 1
        if value is None:
            continue
        if sign * value >= sign * current_value:
            current, current_value = candidate, value
        if sign * value > sign * best_value:
            best, best_value = candidate, value
            since_improvement = 0
        else:
            since_improvement += 1
        if since_improvement >= restarts_every:
            current, current_value = best, best_value
            since_improvement = 0
        trajectory.append(best_value)
    return ClimbResult(best, best_value, start_value, evaluations, trajectory)
