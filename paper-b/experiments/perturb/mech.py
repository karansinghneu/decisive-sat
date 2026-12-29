"""MECH test: does UP propagate through a nonlinear vertex the way it does
through XOR?  At an XOR vertex, fixing all-but-one incident edge ALWAYS forces
the last.  We measure, for each (func_type, degree, charge), the fraction of
"all-but-one edges assigned" states at which UP does NOT force the last edge
(UP stalls).  Computed two ways and cross-checked:
  (a) from the accept predicate (constraint forces last edge iff exactly one of
      its two values is accepting given the other d-1);
  (b) from the real UP propagator run on the single-vertex gadget CNF.
"""

from __future__ import annotations

from engine import CompiledCNF, OPEN, UnitPropagation
from perturb import accepts, vertex_clauses


def stall_profile(func_type, d, chi, seed=2026):
    """Return dict with counts over all (free-position j, other-d-1 assignment)."""
    vars_ = list(range(1, d + 1))
    cnf = None
    from engine import CNF
    clauses = vertex_clauses(vars_, func_type, chi, seed)
    cnf = CNF.build(d, clauses, "gadget")
    cc = CompiledCNF(cnf)
    up = UnitPropagation(cc)

    forced = stalled = conflict = 0
    up_forced = up_stalled = up_conflict = 0
    mismatches = 0
    total = 0
    for j in range(d):                      # free variable (edge) position
        others = [i for i in range(d) if i != j]
        for mask in range(1 << (d - 1)):    # assignment to the other d-1
            total += 1
            # --- theory from accept predicate ---
            acc = {0: False, 1: False}
            for bj in (0, 1):
                bits = [0] * d
                bits[j] = bj
                for bi, pos in zip(range(d - 1), others):
                    bits[pos] = (mask >> bi) & 1
                if accepts(func_type, tuple(bits), chi, seed):
                    acc[bj] = True
            n_acc = int(acc[0]) + int(acc[1])
            if n_acc == 0:
                conflict += 1
            elif n_acc == 1:
                forced += 1
            else:
                stalled += 1
            # --- real UP on the gadget ---
            t = f = 0
            for bi, pos in zip(range(d - 1), others):
                var = pos  # internal bit index = DIMACS var - 1 = pos
                if (mask >> bi) & 1:
                    t |= 1 << var
                else:
                    f |= 1 << var
            status, t2, f2 = up.closure(t, f)
            jbit = 1 << j
            if status != OPEN:
                # CONFLICT or SAT-with-all-assigned; treat CONFLICT as conflict
                from engine import CONFLICT
                if status == CONFLICT:
                    up_conflict += 1
                    up_last = "conflict"
                else:
                    # SAT reached: all clauses satisfied. j may or may not be set.
                    up_last = "forced" if (t2 | f2) & jbit else "stalled"
                    if up_last == "forced":
                        up_forced += 1
                    else:
                        up_stalled += 1
            else:
                if (t2 | f2) & jbit:
                    up_forced += 1
                    up_last = "forced"
                else:
                    up_stalled += 1
                    up_last = "stalled"
            # compare theory vs UP
            theory = "conflict" if n_acc == 0 else ("forced" if n_acc == 1 else "stalled")
            if theory != up_last:
                mismatches += 1
    return dict(func=func_type, d=d, chi=chi, total=total,
                forced=forced, stalled=stalled, conflict=conflict,
                stall_frac=stalled / total,
                up_forced=up_forced, up_stalled=up_stalled, up_conflict=up_conflict,
                up_theory_mismatches=mismatches)


def main():
    print("MECH: UP stalling at a single vertex ('all-but-one edges assigned').")
    print("stall_frac = fraction of such states where the last edge is NOT forced.\n")
    print(f"{'func':5} {'d':>2} {'chi':>3} {'total':>6} {'forced':>6} {'stall':>6} "
          f"{'confl':>6} {'stall_frac':>10} {'UPmatch':>8}")
    for d in (2, 3, 4):
        for func in ("xor", "and", "maj", "rand"):
            for chi in (0, 1):
                r = stall_profile(func, d, chi)
                match = "OK" if r["up_theory_mismatches"] == 0 else f"MISM={r['up_theory_mismatches']}"
                print(f"{r['func']:5} {r['d']:>2} {r['chi']:>3} {r['total']:>6} "
                      f"{r['forced']:>6} {r['stalled']:>6} {r['conflict']:>6} "
                      f"{r['stall_frac']:>10.4f} {match:>8}")
        print()


if __name__ == "__main__":
    main()
