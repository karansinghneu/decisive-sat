"""Exact small-instance experiments on "decisive information" in SAT.

The package deliberately separates questions that are easy to conflate:

* evaluation: is the value of ``F`` fixed on every completion of a partial assignment?
* certification: does a partial assignment plus a cheap propagator certify SAT?
* refutation: do all branches over a variable set end in propagator conflicts?
* decision: do all branches end in propagator-decided leaves (SAT or UNSAT)?
"""

from decisive_sat.cnf import CNF

__all__ = ["CNF"]
