# Is `sb_gauss = cov(G,W)` robust to the CNF ENCODING of nonlinear vertices?

Computation-first. Every number is an **exact** computation (exact strong-backdoor
searches via implicit hitting sets, cross-checked against brute-force subset
enumeration). Standard library only, Python 3.13. No imports from outside this
directory; the engine/graphs are a clean standalone reimplementation of the
sibling `perturb/` approach.

**Question.** The sibling experiment found, under a DIRECT CNF encoding of
nonlinear vertices ("forbid every non-accepting assignment on the incident
edges", NO auxiliary variables), that the strong UP+Gauss backdoor obeys
`sb_gauss = cov(G,W)` = min # of 2-core edges to fix so every nonlinear vertex
has ≤1 free incident 2-core edge (exactly `deg_2core − 1` at k=1, exact in the
expander regime; an UPPER bound `sb_gauss ≤ cov` in 100% of direct-encoding
cases). **Caveat flagged by the sibling: this may be encoding-dependent.** We
re-test under an AUXILIARY-VARIABLE encoding.

## The two encodings (both implemented in `encode.py`)

Linear (XOR) vertices are encoded identically in BOTH encodings — the canonical
forbid-CNF parity class — so the Gaussian-elimination backbone (which detects
those parity clauses) is bit-identical across encodings. **Only the nonlinear
vertices change.** This isolates the variable under test.

- **direct** — one clause per non-accepting assignment over the incident edge
  variables. No aux vars. (The sibling's load-bearing encoding.)
- **aux** — a standard Tseitin CNF of a sum-of-products (DNF) circuit. For each
  ACCEPTING minterm `m` of `g_v` we add a fresh product-gate variable `p_m` with
  the full double-implication `p_m ↔ (lit_1 ∧ … ∧ lit_d)` (d binary clauses
  `¬p_m ∨ lit_i` plus one clause `p_m ∨ ¬lit_1 ∨ … ∨ ¬lit_d`), and one output
  clause `(p_{m1} ∨ … ∨ p_{m|A|})` forcing at least one accepting product to
  hold. Edge variables now appear only in 2-literal gate clauses and the product
  clauses; the single wide forbid-clause-set over edges is gone. Aux vars are
  functionally determined by the edges (full equivalence gates).

This is the generic, function-agnostic "CNF-of-a-circuit" construction (works
for AND / MAJ / rand uniformly). `#aux = #accepting minterms`: `2^{d-1}` for a
balanced function, 1 for AND(χ=1), `2^d−1` for AND(χ=0). **Simplification
flagged:** a *different* aux circuit (e.g. an adder/comparator threshold circuit
for MAJ, or a BDD encoding) could give different aux numbers again; we test one
clean, standard circuit. The qualitative verdict (below) is driven by a
mechanism — gate-dangling under UP — that any gate-decomposed encoding shares.

For the aux encoding `sb_gauss` / `sb_up` are each measured under two treatments:
**(all)** the backdoor may include aux variables, and **(edge)** the backdoor is
restricted to the original edge variables.

## Validation (`out_validate.txt`) — reimplementation is sound

- k=0 pure Tseitin reproduces `sb_gauss=0`, `sb_up=cyclomatic c` under BOTH
  encodings (5/5 graphs).
- DIRECT encoding reproduces the sibling's `sb_gauss = cov` on the known cases
  (including the known `rand`/grid3x3 k=1 UNSAT-collapse to 0).
- aux encoding is **SAT-equivalent to direct**: edge-projected satisfying sets
  are identical on every small instance (brute force over all vars). The aux
  circuit encodes the same Boolean constraint — confirmed, not assumed.
- implicit strong-backdoor == brute force on 144 small checks (both encodings,
  UP and UP+Gauss, both treatments). Scaling cross-check (`out_verify2.txt`):
  the surprising larger-instance aux numbers (e.g. `aux_edge=7` vs `dir=5`;
  `aux_edge=0` vs `dir=2`) all match brute force edge-restricted. **No
  measurement bug; the divergence below is real.**

## Headline result (`out_run.txt`): the law is ENCODING-SPECIFIC

Match rates of `sb_gauss` against `cov(G,W)`, over 64 (graph,k) instances per
function (k=1..5, 13 graphs: C6, prism3/4/5, ladder5, grid2x3, grid3x3, K4,
wheel5, cubic8, cubic10, theta+tail, prism3+2tails):

| function | direct = cov | aux(edge) = cov | aux(edge) = direct | aux(all) ≤ direct |
|----------|-------------|-----------------|--------------------|-------------------|
| maj  | 55/64 | **22/64** | 22/64 | 22/63 |
| rand | 44/64 | **16/64** | 23/64 | 42/64 |
| and  | 54/64 | **15/64** | 12/64 | 13/64 |

`cov` predicts `sb_gauss` well under the DIRECT encoding (the sibling result) and
**fails badly under the aux encoding** (≈1/4 of cases for maj, worse for and).
All the agreement is concentrated at k=1 (see below); it collapses for k≥2.

### k=1 (single nonlinear 2-core vertex): the `deg_2core − 1` law SURVIVES

For every expander/generic graph (prism3/4/5, ladder5, grid2x3, grid3x3, K4,
wheel5, cubic8, cubic10) and maj/and, k=1 gives `aux_edge = aux_all = direct =
cov = deg_2core − 1`, exactly. For `rand`, k=1 reproduces the direct encoding's
UNSAT-collapse identically (both 0 where the sibling saw 0). **So the single-
vertex `deg_2core − 1` law is encoding-robust in the regime where it was clean.**
The only k=1 deviation is on the low-cyclomatic leak-mode graph theta+tail under
rand (`aux_edge=1`, `direct=2`) — i.e. exactly where the direct law was already
caveated.

### k ≥ 2: `sb_gauss(aux)` diverges from both `cov` and `sb_gauss(direct)`

- **maj / and:** `sb_gauss(aux) ≥ sb_gauss(direct)` and the gap GROWS with k.
  The direct `cov` is *subadditive* (a shared 2-core edge, once fixed, satisfies
  the "≤1 free edge" requirement of BOTH its endpoints). Under aux this sharing
  largely stops working, so the aux cost climbs toward (but does not cleanly
  equal) the *additive* `Σ_v (deg_2core(v) − 1)`. Representative (maj, `aux_edge`
  vs `direct`/`cov`):

  | graph | k=1 | k=2 | k=3 | k=4 | k=5 |
  |-------|-----|-----|-----|-----|-----|
  | prism5 direct/cov | 2 | 3 | 4 | 5 | 5 |
  | prism5 aux(edge)  | 2 | 3 | 6 | 8 | 9 |
  | grid3x3 direct/cov | 1 | 2 | 2 | 4 | 5 |
  | grid3x3 aux(edge)  | 1 | 2 | 4 | 6 | 8 |

  **Consequence for the theorem:** the UPPER bound `sb_gauss ≤ cov` is FALSE
  under the aux encoding — `aux_edge` strictly EXCEEDS `cov` in the majority of
  k≥2 rows (e.g. prism5 k=5: 9 > 5). The covering argument relied on the direct
  encoding, and it does not hold here.

- **rand:** mixed and messier — aux often SMALLER than direct (`aux(all) ≤
  direct` 42/64), because the aux encoding triggers UNSAT-collapse even more
  readily (e.g. grid2x3 rand: `aux_edge` falls to 0 at k≥3 while `direct=2`).
  So for rand the aux backdoor is frequently *below* cov, not above.

There is **no clean closed form** for `sb_gauss(aux)`: it sits between the
subadditive `cov` and the additive `Σ(deg−1)` for maj/and, and drops below cov
via collapse for rand. Encoding-dependent and messy.

### Do aux variables enter the minimum backdoor?

`aux(all) ≤ aux(edge)` always (restricting the pool to edges cannot help), but
the gap is 0 or 1 almost everywhere. Allowing aux variables into the backdoor
shaves at most ~1 (only in dense `maj` cases, e.g. prism3 k=4: all=6, edge=7)
and **never restores `cov`.** So: aux variables occasionally enter the minimum
backdoor, but the divergence from `cov` is NOT an artifact of aux-variable
fixability — it is a genuine weakening of propagation (next section).

## MECHANISM (`out_run.txt`, bottom): WHY aux inflates — UP stalls on gates

Single isolated vertex, fix all-but-one incident edge, ask whether UP decides
(forces/conflicts) the last edge or STALLS (leaves it OPEN):

| func | d=2 χ0 | d=2 χ1 | d=3 χ0 | d=3 χ1 | d=4 χ0 | d=4 χ1 |
|------|--------|--------|--------|--------|--------|--------|
| **direct** (any func) | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 |
| aux  and  | 0.50 | 0.00 | 0.75 | 0.00 | 0.875 | 0.00 |
| aux  maj  | 0.50 | 0.00 | 0.25 | 0.25 | 0.50 | 0.125 |
| aux  rand | 0.00 | 0.50 | 0.25 | 0.25 | 0.25 | 0.25 |

- **Direct NEVER stalls** (0.00 for every function/charge). The single wide
  forbid clause acts as a strong watcher: once d−1 edges are fixed, the vertex
  is either forced on the last edge or recognised as locally SATISFIED — in both
  cases the state is DECIDED. This is exactly why fixing `cov` edges makes every
  nonlinear vertex "disappear" and Gauss finishes the job.
- **Aux STALLS** for nonlinear vertices (positive fractions, same shape the
  sibling measured for the local accept-predicate). When both completions of the
  last edge are accepting, the DNF gates split the surviving output clause
  `(p_a ∨ p_b)` between the two completions and UP forces nothing: the gate
  variables dangle in an OPEN state the direct encoding would have closed to SAT.
  Fixing d−1 edges no longer linearises the vertex ⇒ `cov` edges are no longer a
  strong backdoor ⇒ you must fix more. (XOR-under-aux still never stalls, 0.00 —
  parity forces regardless — which is consistent with XOR vertices being
  encoding-irrelevant here.)

So the inflation is **mechanistically explained**: the direct wide-clause
encoding has a propagation property (UP closes the vertex once d−1 edges are set)
that the gate-decomposed aux encoding loses.

## sb_UP under aux (`out_run.txt`)

`sb_UP` was already "messy / no closed form" under direct (sibling). Under aux it
inflates further and tracks the aux `sb_gauss` closely (gates are opaque to
Gauss, so Gauss adds little once vertices are gate-encoded). For `rand`, aux UP
drops BELOW `c` via collapse (e.g. grid2x3 rand `sb_up` edge → 0). UP is likewise
encoding-dependent; the aux gates change stalling exactly as the mechanism table
shows.

## Stability under aux (`out_run.txt`, bottom)

Qualitatively the same as direct: maj/rand are charge-insensitive on generic
graphs; AND flips to 0/collapse at χ=1 (the known AND unit-clause degeneracy),
under aux just as under direct. rand's `aux_edge` sb_gauss is stable across seeds
(K4, prism4 all = 2 = cov; grid3x3 mostly 0 via collapse, one seed 1). So the
p/charge/function stability *story* carries over — but the *value* of sb_gauss
does not, because the general-k law itself is gone.

## Decision question — explicit answer

**Is `sb_gauss = cov(G,W)` an artifact of the direct no-aux encoding, or does it
survive the auxiliary-variable encoding?**

- The **general-k equality `sb_gauss = cov` is ENCODING-SPECIFIC** — an artifact
  of the direct wide-clause encoding. Under the aux (Tseitin circuit) encoding it
  fails for k≥2 (≈22/64 match for maj, worse otherwise), under BOTH treatments of
  aux variables.
- The **UPPER BOUND `sb_gauss ≤ cov` does NOT survive**: under aux, `sb_gauss`
  STRICTLY EXCEEDS `cov` in the majority of k≥2 maj/and instances. The covering
  argument depends on the direct encoding's "fix d−1 edges ⇒ vertex decided"
  property, which the gates break.
- The **single-vertex k=1 law `sb_gauss = deg_2core − 1` DOES survive** (both
  treatments) in the expander/generic regime where it was clean, and the k=1
  rand collapse is reproduced identically. This is the robust kernel.

**Blunt verdict: GAUSS_COVER is encoding-SPECIFIC, not encoding-robust.** A
theorem of the form `sb_gauss ≤ cov` (or `=`) is a statement about the DIRECT
forbid-CNF encoding and MUST be stated as such; it is false for the standard
Tseitin-circuit encoding of the same nonlinear constraints (there `sb_gauss` can
exceed `cov`). The only encoding-robust fact is the k=1 fragility law: a single
nonlinear 2-core vertex of degree d forces `sb_gauss = d−1` regardless of
encoding (in the expander regime). The deeper robust phenomenon is directional
and qualitative: **nonlinear 2-core vertices destroy the Gaussian shortcut**
(`sb_gauss` jumps from 0 the moment k≥1, in every encoding) — but the precise
*cost* is encoding-dependent, and the direct encoding is the *cheapest* (most
UP-friendly) of them, so `cov` is a lower-ish anchor, not a universal law.

## Files

- `engine.py` — CNF, bitmask propagators (none/UP/UP+Gauss), strong backdoor
  (implicit hitting sets + brute-force reference, with optional `allowed_mask`
  restriction), 2-core / cyclomatic, Graph.
- `graphs.py` — graph families.
- `encode.py` — both encodings, `accepts`, `cov(G,W)`.
- `validate.py` → `out_validate.txt` — soundness checks.
- `run.py` → `out_run.txt` — the two-encoding tables, mechanism, stability.
- `verify2.py` → `out_verify2.txt` — scaling cross-check of the aux numbers vs
  brute force.

## Things simplified / uncertain (flagged)

- **One aux circuit tested.** The DNF/product-gate Tseitin encoding is standard
  and function-agnostic, but a different circuit (adder/comparator MAJ, BDD) is a
  different third encoding and would give its own numbers. The verdict
  "encoding-specific" is strengthened, not weakened, by this: two standard
  encodings already disagree. The mechanism (gate-dangling under UP) is generic
  to gate decompositions, so we expect other aux encodings to also break
  `sb_gauss ≤ cov`, but we did not measure them.
- Graphs are small (≤15 edges of 2-core; aux adds up to ~60 vars for wheel5 AND).
  One aux(all) measurement (cubic10 maj k=5) hit the 12M-tick budget and is shown
  as `--`; its edge-restricted value (10) is reported.
- `rand` is one fixed sample per degree (seed 2026 for the main tables); seed
  sweep (K4/prism4/grid3x3) shows the collapse set is mildly seed-sensitive, as
  in the sibling.
- Linear XOR vertices are left in the direct encoding in BOTH runs by design
  (otherwise Gauss would detect nothing and the comparison would be vacuous).
