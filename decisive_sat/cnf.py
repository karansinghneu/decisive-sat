"""CNF formulas, bitmask helpers, and exhaustive semantics for small instances.

Conventions
-----------
* Variables are numbered ``1..num_vars`` (DIMACS style); literal ``+v`` / ``-v``.
* Internally variable ``v`` is bit ``v - 1`` of a Python integer.
* A partial assignment is a pair of disjoint bitmasks ``(t, f)`` holding the
  variables set to true and to false.
* A total assignment is an integer ``a`` whose bit ``v - 1`` is the value of ``v``.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass, field
from typing import Any, Iterable, Iterator

import numpy as np

LOGGER = logging.getLogger(__name__)

Clause = tuple[int, ...]

MAX_EXHAUSTIVE_VARS = 22


def iter_bits(mask: int) -> Iterator[int]:
    """Yield the indices of set bits of ``mask`` in increasing order."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def popcount(mask: int) -> int:
    """Return the number of set bits of a non-negative integer."""
    return mask.bit_count()


@dataclass(frozen=True)
class CNF:
    """An immutable CNF formula.

    Use :meth:`build` to construct instances; it normalises clauses (sorted,
    duplicate literals removed), drops tautological clauses, and removes
    duplicate clauses so that structural statistics are well defined.
    """

    num_vars: int
    clauses: tuple[Clause, ...]
    name: str = "cnf"
    meta: dict[str, Any] = field(default_factory=dict, compare=False, hash=False)

    @staticmethod
    def build(
        num_vars: int,
        clauses: Iterable[Iterable[int]],
        name: str = "cnf",
        meta: dict[str, Any] | None = None,
    ) -> "CNF":
        """Normalise ``clauses`` and return a validated formula.

        Raises:
            ValueError: if a literal is zero or refers to a variable outside
                ``1..num_vars``.
        """
        if num_vars < 0:
            raise ValueError("num_vars must be non-negative")
        normalised: list[Clause] = []
        seen: set[Clause] = set()
        dropped_tautologies = 0
        for clause in clauses:
            lits = set(int(lit) for lit in clause)
            for lit in lits:
                if lit == 0 or abs(lit) > num_vars:
                    raise ValueError(f"literal {lit} out of range for {num_vars} variables")
            if any(-lit in lits for lit in lits):
                dropped_tautologies += 1
                continue
            normalised_clause = tuple(sorted(lits, key=lambda lit: (abs(lit), lit)))
            if normalised_clause in seen:
                continue
            seen.add(normalised_clause)
            normalised.append(normalised_clause)
        if dropped_tautologies:
            LOGGER.debug("%s: dropped %d tautological clauses", name, dropped_tautologies)
        return CNF(num_vars, tuple(normalised), name, dict(meta or {}))

    @property
    def num_clauses(self) -> int:
        """Number of (distinct, non-tautological) clauses."""
        return len(self.clauses)

    @property
    def size(self) -> int:
        """Total number of literal occurrences."""
        return sum(len(clause) for clause in self.clauses)

    def used_variables(self) -> list[int]:
        """Variables that occur in at least one clause, in increasing order."""
        used = {abs(lit) for clause in self.clauses for lit in clause}
        return sorted(used)

    def with_name(self, name: str, **meta: Any) -> "CNF":
        """Return a copy with a new name and merged metadata."""
        merged = dict(self.meta)
        merged.update(meta)
        return CNF(self.num_vars, self.clauses, name, merged)

    def to_dimacs(self) -> str:
        """Serialise to DIMACS CNF text."""
        lines = [f"c {self.name}", f"p cnf {self.num_vars} {self.num_clauses}"]
        lines.extend(" ".join(str(lit) for lit in clause) + " 0" for clause in self.clauses)
        return "\n".join(lines) + "\n"

    @staticmethod
    def from_dimacs(text: str, name: str = "dimacs") -> "CNF":
        """Parse DIMACS CNF text (comments and a ``p cnf`` header are required)."""
        num_vars = None
        clauses: list[list[int]] = []
        current: list[int] = []
        for raw_line in text.splitlines():
            line = raw_line.strip()
            if not line or line.startswith("c") or line.startswith("%"):
                continue
            if line.startswith("p"):
                parts = line.split()
                if len(parts) < 4 or parts[1] != "cnf":
                    raise ValueError(f"bad DIMACS header: {line!r}")
                num_vars = int(parts[2])
                continue
            for token in line.split():
                lit = int(token)
                if lit == 0:
                    clauses.append(current)
                    current = []
                else:
                    current.append(lit)
        if num_vars is None:
            raise ValueError("missing DIMACS header")
        if current:
            clauses.append(current)
        return CNF.build(num_vars, clauses, name=name)


def evaluate(cnf: CNF, assignment: int) -> bool:
    """Evaluate ``cnf`` on a total assignment encoded as an integer."""
    for clause in cnf.clauses:
        if not any(((assignment >> (abs(lit) - 1)) & 1) == (1 if lit > 0 else 0) for lit in clause):
            return False
    return True


def truth_table(cnf: CNF) -> np.ndarray:
    """Return the Boolean truth table of ``cnf`` (index = assignment integer).

    Raises:
        ValueError: if the formula has more than ``MAX_EXHAUSTIVE_VARS`` variables.
    """
    n = cnf.num_vars
    if n > MAX_EXHAUSTIVE_VARS:
        raise ValueError(f"truth table needs n <= {MAX_EXHAUSTIVE_VARS}, got {n}")
    points = np.arange(1 << n, dtype=np.int64)
    alive = np.ones(1 << n, dtype=bool)
    bit_cache: dict[int, np.ndarray] = {}
    for clause in cnf.clauses:
        satisfied = np.zeros(1 << n, dtype=bool)
        for lit in clause:
            var = abs(lit) - 1
            bits = bit_cache.get(var)
            if bits is None:
                bits = ((points >> var) & 1).astype(bool)
                bit_cache[var] = bits
            satisfied |= bits if lit > 0 else ~bits
        alive &= satisfied
        if not alive.any():
            break
    return alive


def models(cnf: CNF) -> np.ndarray:
    """Return all satisfying total assignments as a sorted ``int64`` array."""
    table = truth_table(cnf)
    return np.flatnonzero(table).astype(np.int64)


def is_satisfiable_bruteforce(cnf: CNF) -> bool:
    """Decide satisfiability by exhaustive enumeration (small ``n`` only)."""
    return bool(truth_table(cnf).any())


def rename(cnf: CNF, permutation: list[int], flips: list[bool], name: str | None = None) -> CNF:
    """Apply a variable permutation and polarity flips (an isomorphism of formulas).

    Args:
        cnf: input formula.
        permutation: ``permutation[v - 1]`` is the new index (1-based) of variable ``v``.
        flips: ``flips[v - 1]`` negates every occurrence of variable ``v``.
        name: optional name of the result.
    """
    if sorted(permutation) != list(range(1, cnf.num_vars + 1)):
        raise ValueError("permutation must be a bijection on 1..num_vars")
    if len(flips) != cnf.num_vars:
        raise ValueError("flips must have one entry per variable")
    new_clauses = []
    for clause in cnf.clauses:
        new_clause = []
        for lit in clause:
            var = abs(lit)
            sign = 1 if lit > 0 else -1
            if flips[var - 1]:
                sign = -sign
            new_clause.append(sign * permutation[var - 1])
        new_clauses.append(new_clause)
    return CNF.build(cnf.num_vars, new_clauses, name or f"{cnf.name}-renamed", cnf.meta)
