# Perturbing Tseitin formulas with nonlinear vertex constraints

Computation-first study. Every number below is an **exact** computation (exhaustive
search / exact backdoor searches), not an estimate. Standard library only,
Python 3.13. All measures cross-checked against brute force.

## What was built

- `engine.py` — clean reimplementation of CNF, bitmask propagators (`none`, `up`,
  `up+gauss`), decisive-information measures (`weak_backdoor`, `strong_backdoor`
  via implicit hitting sets + brute-force reference, `adaptive_depth` via memoised
  iterative deepening), and the Tseitin edge-deletion game (`g_forest`,
  `g_edgeless`). Pure Python; no networkx/numpy.
- `perturb.py` — hybrid Tseitin builder. Each vertex imposes a Boolean constraint
  on its incident edges; linear vertices use XOR, the `k` nonlinear vertices use
  AND / MAJORITY / a fixed random non-affine function. All constraints use the
  **same canonical "forbid every non-accepting assignment" CNF** that the reference
  uses for XOR.
- `graphs.py` — cycles, paths, tadpoles (cycle+tail), thetas, ladders/prisms,
  grids, K4, wheels, bowtie, random cubic graphs. Pure Python.
- `validate.py`, `mech.py`, `run_experiments.py`, `analyze.py`, `analyze2.py` —
  experiments. Raw outputs saved as `out_*.txt`.

## CNF encoding choices (LOAD-BEARING — stated explicitly)

1. **Uniform forbid-CNF.** Every vertex constraint `g_v(edges)=1` is encoded by
   one clause per non-accepting assignment (the clause false only there). This is
   exactly the reference XOR encoding, so pure vertices are bit-identical to the
   reference. It is the fairest uniform choice, but it is *a* choice; e.g. an
   AND(=1) vertex becomes `d` unit clauses, AND(=0) becomes a single width-`d`
   clause. A different encoding of the same function (e.g. with auxiliary vars)
   would change UP/backdoor behaviour. All results are relative to this encoding.
2. **Nonlinear function definitions** (`d` = degree, `chi` = vertex charge):
   - `and`: accept iff `(x_1∧…∧x_d) == chi`.
   - `maj`: accept iff `MAJ(x)==chi`, `MAJ(x)=1` iff `sum(x) > d/2` (strict; for
     even `d` the half-point is a 0).
   - `rand`: accept iff `h_d(x)==chi`, `h_d` a **balanced** random non-affine
     function for `d≥3` (seed 2026); for `d=2` no balanced non-affine function
     exists, so an unbalanced (1-or-3) random non-affine function is used.
   - A **degree-≤1 vertex cannot be made nonlinear** (every ≤1-bit function is
     affine); such a "perturbation" silently falls back to XOR. This matters for
     tree leaves.
3. **Charge convention.** Unless a charge-sensitivity run says otherwise, charge 1
   sits on a fixed reference vertex that is never perturbed, 0 elsewhere — so every
   perturbed vertex has `chi=0`. (Charge matters a lot for AND; see below.)

## Validation: k=0 reproduces the known pure-Tseitin equalities (PASS)

`out_validate.txt`: for all 22 test graphs (cycles, tadpoles, thetas, K4,
prisms, ladders, grids, wheels, bowtie, random cubic), the pure odd-charge
formula gives, **with zero exceptions**:

- `dt_UP == g_forest`
- `sb_UP == c` (cyclomatic number)
- `sb_gauss == 0`

and the implicit-hitting-set `sb_UP` equals the brute-force `sb_UP` on every
graph ≤12 edges. The reimplementation is sound. Additionally (`out_analyze.txt`)
48 *perturbed* instances were cross-checked: implicit `sb_UP`, `sb_gauss` and
`adaptive_depth` all match brute force exactly. **No measurement bug.**

## MECH (stalling mechanism): CONFIRMED

`out_mech.txt`. For a single vertex, over all "all-but-one incident edge
assigned" states, fraction where the last edge is **not** forced (UP stalls):

| func | d=2 χ=0 | d=2 χ=1 | d=3 χ=0 | d=3 χ=1 | d=4 χ=0 | d=4 χ=1 |
|------|---------|---------|---------|---------|---------|---------|
| xor  | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| and  | 0.50 | 0.00 | 0.75 | 0.00 | 0.875 | 0.00 |
| maj  | 0.50 | 0.00 | 0.25 | 0.25 | 0.50 | 0.125 |
| rand | 0.00 | 0.50 | 0.25 | 0.25 | 0.25 | 0.25 |

- **XOR never stalls** (stall fraction 0 everywhere): fixing all-but-one edge
  always forces the last. This is the entire reason pure-Tseitin backdoors equal
  graph parameters.
- **Every nonlinear function stalls** in at least one charge setting, with
  positive fraction. AND(χ=0) stalls most and grows with degree (`1 − 2^{-(d-1)}`
  shape). AND(χ=1) is the degenerate opposite (it forces *everything* via unit
  clauses, stall 0).
- **UP matches the accept-predicate theory exactly** (0 mismatches in every row):
  UP forces the last edge iff exactly one value is accepting, stalls iff both are,
  conflicts iff neither — confirming the mechanism precisely, not just its
  existence.

MECH is confirmed: nonlinear vertices break the "last-edge is forced" property
that XOR vertices have, and UP's behaviour is exactly the local constraint's
forcing behaviour.

## sb_gauss: jumps from 0 at k=1; clean exact-ish formula (HYBRID alive here)

**Does sb_gauss jump from 0 as soon as k≥1? YES, immediately.** A single nonlinear
2-core vertex destroys the Gaussian-elimination shortcut.

**By how much — exact law at k=1 (degree effect):** for MAJ and rand,
```
sb_gauss(single nonlinear vertex v) = (# incident 2-core edges of v) − 1
```
Measured (`out_experiments.txt`, degree-effect tables), exact every time:

| graph | vertex degree (in 2-core) | sb_gauss (maj/rand) |
|-------|--------------------------|---------------------|
| grid3x3 corner | 2 | 1 |
| grid3x3 edge   | 3 | 2 |
| grid3x3 center | 4 | 3 |
| wheel5 rim     | 3 | 2 |
| wheel5 hub     | 5 | 4 |
| wheel6 hub     | 6 | 5 |
| theta+tail S (2-core-deg 3, the tail edge is a bridge, not counted) | 3 | 2 |

So the cost of one nonlinear vertex to the Gaussian solver scales **linearly with
its 2-core degree** (bridge/tail edges don't count). Tree vertices (≤1 incident
2-core edge) cost 0.

**General k — exact empirical formula (EMPIRICAL CONJECTURE):**
```
sb_gauss(nonlinear set N)  =  min |S|  over edge sets S ⊆ (2-core edges)
                              s.t. every v ∈ N keeps ≤ 1 free incident 2-core edge
```
i.e. a covering where each nonlinear vertex must have all-but-one of its 2-core
edges fixed. Results (`out_analyze.txt`, `out_analyze2.txt`):

- This is a **proven-direction upper bound**: `sb_gauss ≤ covering` held in
  **100%** of cases (every single mismatch is `meas < pred`, never `>`). Any such
  `S` makes every nonlinear vertex linear/decidable, so gauss decides the residual.
- It is **exact in the generic / high-expansion regime**: AND 38/39, MAJ 37/39,
  rand 31/39 exact on prisms, ladders, grids, K4, wheels, cubic graphs.
- It **over-predicts (sb_gauss strictly smaller)** in two identified leak modes:
  (a) low cyclomatic number (theta+tail, prism+2tails): sb_gauss saturates below
      the covering because the whole linear system has few independent cycles;
  (b) UNSAT-collapse: a nonlinear perturbation (common for `rand`, and `and` at
      certain charges) makes the formula UNSAT **and gauss-refutable with fewer
      fixes** — in the extreme, `sb_gauss = 0` even at k=1 (e.g. ladder5 / grid3x3
      corner with `rand`).

Verdict for sb_gauss: **HYBRID alive.** There is a clean, interpretable exact
upper bound with an exact k=1 law; the leak modes are understood and themselves
structural. This looks worth a proof attempt (upper bound is essentially a
theorem; equality in the expander regime is the conjecture).

## sb_UP and dt_UP: small, bounded, but MESSY (no exact closed form)

**dt_UP** (adaptive UP depth) stays very close to the pure-linear prediction
`g_forest`. Gaps `dt_UP − g_forest` over k=0..5 (`out_analyze2.txt`):

- `rand`: **gap ≡ 0 for all k, all graphs.** Adaptive UP fully absorbs random
  nonlinear vertices — the linear baseline g_forest predicts dt_UP exactly.
- `and`/`maj`: gap grows slowly and sub-linearly, e.g. prism `[0,0,0,1,1,2]`,
  cubic10 `[0,0,0,1,2,2]` (maj). Bounded by ~3 even at k=5 on 15-edge graphs. No
  clean closed form; position- and function-dependent. (K4/maj stays gap 0.)

**sb_UP** (strong UP backdoor). The analogous "feedback-edge-set ∩ cover" formula
(`min |S|` s.t. `G−S` is a forest *and* each nonlinear vertex keeps ≤1 free edge)
is **not a clean fit**: it is neither a consistent upper nor lower bound (both
`meas>pred` and `meas<pred` occur), exact only ~45–53% of the time. `meas>pred`
happens because UP is weaker than gauss — resolving a nonlinear vertex to ≤1 free
edge does not guarantee UP decides the branch — and `meas<pred` happens in the
low-c / collapse regimes. So `sb_UP = c + correction` has **no clean per-vertex
additive correction**.

Verdict for dt_UP / sb_UP: **HYBRID messy.** g_forest / c remain good *approximate*
predictors (gaps are small and bounded, and exactly 0 for rand's dt_UP), but there
is no exact closed-form correction. The "per 2-core vertex add its degree−1, per
tree vertex add 0" guess from the brief is **refuted** for the UP measures (it is
the right idea only for `sb_gauss`).

## Position effect (summary)

(`out_experiments.txt`, position-effect tables on tadpoles, theta+tail,
prism3+2tails.) Making a **tree-part** vertex nonlinear costs **0** on all three
measures (`sb_gauss` stays 0, `dt_UP`/`sb_UP` unchanged) — because a tree vertex
has ≤1 incident 2-core edge, so there is nothing to break. Making a **2-core**
vertex nonlinear raises `sb_gauss` by `(2-core-deg − 1)` and mildly perturbs
`dt_UP`/`sb_UP`. **Degradation is entirely a 2-core phenomenon.** The signal lives
overwhelmingly in `sb_gauss`; for low-cyclomatic graphs `dt_UP`/`sb_UP` don't move
at all (they equal g_forest/c regardless of which single vertex is perturbed).

## Degree effect (summary)

Cost scales with **2-core degree**, not raw degree: `sb_gauss(k=1) = deg₂꜀ₒᵣₑ − 1`
exactly (bridges excluded). `dt_UP`/`sb_UP` increase only weakly with degree.

## Function-type / charge stability

- **MAJ and rand are the stable, clean families** — they obey the deg−1 law and
  are charge-insensitive.
- **AND is the irregular one.** Its canonical CNF degenerates by charge: AND(χ=1)
  = `d` unit clauses (forces all incident edges → often flips the formula to UNSAT
  with `sb_gauss=0`, trivially decisive); AND(χ=0) = one width-`d` clause (maximal
  stalling). Charge-sensitivity runs: AND flips `sb_gauss` between `deg−1` (χ=0)
  and `0`/UNSAT (χ=1), whereas MAJ/rand give `deg−1` for both charges. Report AND
  results with this caveat.
- **rand additionally tends to collapse the formula to UNSAT** (and sometimes
  gauss-refutable), making its `sb_gauss`/`sb_UP` smaller and its `dt_UP` gap zero.

## Blunt verdict

- **Validation:** k=0 reproduces `dt_UP=g_forest`, `sb_UP=c`, `sb_gauss=0` exactly
  (22/22). Reimplementation trustworthy.
- **MECH: CONFIRMED** decisively. XOR never stalls; nonlinear vertices do; UP's
  propagation is exactly the local constraint's forcing predicate.
- **HYBRID:**
  - For **`sb_gauss`: alive and nearly characterizable.** Exact upper bound
    (`sb_gauss ≤` the 2-core covering, 100%), exact k=1 law `deg₂꜀ₒᵣₑ−1`, exact in
    the expander regime, with two structurally-understood leak modes. **Worth a
    proof attempt** (the upper bound looks provable; equality in the expander
    regime is the open conjecture).
  - For **`dt_UP` and `sb_UP`: messy / dead as an exact formula.** g_forest and c
    stay good approximations (small bounded gaps, `rand` dt-gap ≡ 0), but there is
    no clean additive correction; the per-vertex-weight guess is refuted for UP.
- **Biggest single finding:** the Gaussian-elimination advantage of Tseitin
  formulas is *fragile* — one nonlinear 2-core vertex of degree `d` already forces
  `sb_gauss = d−1`, and k of them force a 2-core edge-covering number — whereas the
  unit-propagation measures are *robust*, barely moving from the pure-linear
  baseline.

## Things simplified / uncertain (flagged)

- Results are **relative to the uniform forbid-CNF encoding** (see above). A
  Tseitin-style encoding of the nonlinear functions with auxiliary variables could
  change the UP/backdoor numbers; not tested.
- Graphs are small (≤15 edges for the heavy measures) and the cubic sample is a
  handful of seeds; the covering-formula match rates are over this finite suite,
  not a proof.
- The `rand` function is one fixed sample per degree (seed 2026). A few seeds were
  not swept; `rand`'s UNSAT-collapse behaviour may be seed-sensitive in which
  instances collapse (the *bound* direction is not).
- `AND`'s degeneracy means its numbers partly reflect the encoding of AND, not a
  generic "nonlinear vertex"; MAJ/rand are the more representative families.
- All formulas here are hybrids with a *single* reference charge vertex; richer
  charge patterns were only spot-checked (charge sensitivity).
