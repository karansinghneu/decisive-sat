# Novelty check: injecting nonlinear vertex-constraints into a linear (XOR/GF(2)) parity system

**Question.** The author has proven (pure Tseitin / parity, Theorem 4.4 in
`REPORT.md` (repository root)): `sb_UP = c` (cyclomatic number),
`dt_UP(odd) = g_forest` (edge-deletion search game on the graph), `dt_none = g_edgeless` =
edge-ranking number, and `sb_gauss = 0` (Gaussian-solvable). They now want to characterize how
*injecting nonlinear Boolean constraints at some vertices* of an otherwise-linear parity system
degrades these measures — i.e. how `dt_UP / sb_UP / sb_gauss` grow with the **number and position**
of nonlinear vertices. Core bet: an **exact hybrid parameter** of the form
`g_forest(linear core) + (nonlinear-vertex correction)`.

**Search depth / honesty caveat.** General web search + arXiv/ECCC/publisher pages + targeted
WebFetch. NOT searched: Google Scholar / DBLP full-text, citation graphs of Gaspers–Misra–Ordyniak–
Szeider–Živný and of Galesi–Talebanfard–Torán, SAT/CP/SMT proceedings beyond what surfaced. Absence
of hits below is **not** proof of novelty. Several close papers were read only via abstract/ar5iv,
not in full. Treat the "NOT-FOUND" labels as "not found with this depth."

---

## Q1. Almost-XOR-SAT / near-linear systems ("mostly XOR with a few non-XOR constraints")

**Finding: PARTLY-KNOWN, but the known work is about *approximate satisfiability count*, not about a
structural parameter measuring distance-to-linear of a mixed system.**

- **Crowston, Gutin, Jones, Yeo — "Parameterized Complexity of Satisfying Almost All Linear
  Equations over F2"** (*Theory of Computing Systems*; arXiv:1110.5915, FSTTCS 2011 companion
  1104.1135). This is the closest-named line. It studies MaxLin2: can an assignment satisfy
  (weight) `W − k` of a system of GF(2) equations, parameterized by `k`. Result: W[1]-hard even with
  3 variables/equation and each variable in 3 equations; FPT when each equation has ≤2 variables.
  **Differs fundamentally:** `k` counts *unsatisfied linear equations* (a MaxSAT-above-guarantee
  measure), not *nonlinear constraints inserted into* a linear system. No unit-propagation decision
  depth, no Tseitin/graph structure, no Gaussian-backdoor degradation. It does not model the
  author's object at all.
- **"distance to triviality" (Guo, Hüffner, Niedermeier 2004)** and backdoor sets (Nishimura et al.)
  are the right conceptual frame — "how far is this instance from a tractable class" — but neither
  instantiates it as "number of non-XOR constraints" with a graph characterization.
- **No source found** that defines a parameter "number / position of non-linear constraints in an
  otherwise-XOR system" and bounds solver complexity by it. Specifically **"deletion to XOR-SAT" /
  "distance to XOR-SAT" as a graph/structural parameter was NOT found.**

**Single most relevant reference:** Crowston, Gutin, Jones, Yeo, *Parameterized Complexity of
Satisfying Almost All Linear Equations over F2*, Theory Comput. Syst. (arXiv:1110.5915).

---

## Q2. Backdoors to the linear/affine (XOR) base class

**Finding: PARTLY-KNOWN. The *concept* "strong/weak backdoor to the AFFINE class" exists and its
detection complexity is partly settled, but NO exact graph-parameter characterization of the affine
backdoor size (nothing like `c` or a search-game value) was found, and the SAT (CNF) affine case is
explicitly sidestepped in the main backdoor paper.**

- **Gaspers, Misra, Ordyniak, Szeider, Živný — "Backdoors into Heterogeneous Classes of SAT and
  CSP"** (AAAI 2014; JCSS 2017, arXiv:1509.05725). The canonical heterogeneous-backdoor framework:
  fix a set so each instantiation lands in one of several base classes. Main SAT theorem: Strong
  C-Backdoor Detection is FPT iff the class set has no "bad pair." **Key caveat for us:** a footnote
  states that **Schaefer's AFFINE Boolean formulas "do not correspond naturally to a class of CNF
  formulas, hence we do not consider them"** for SAT. Affine appears only on the **CSP** side, as one
  of the polymorphism-defined tractable classes (min/max/majority/affine/Mal'cev). So the affine-CNF
  backdoor — exactly the author's "fix variables until the rest is pure XOR-SAT / Gaussian-solvable"
  — is a gap in this paper. Detection is handled abstractly, with **no graph parameter** for the
  affine case.
- **Eriksson, Lagerkvist, Ordyniak, Osipov, Panolan, Rychlicki — "Backdoors for Quantified Boolean
  Formulas"** (arXiv:2604.15927, 2026). Gives FPT algorithms for backdoors to AFFINE (plus HORN,
  2-SAT) in QBF, parameterized by backdoor size + quantifier depth; introduces "enhanced backdoors"
  = primal-graph separators of size ≤k. **Differs:** QBF, not SAT; the only graph object is a
  separator (treewidth-flavoured), **not** cyclomatic/edge-deletion-game; no interpolation between a
  linear core and nonlinear insertions; affine detection complexity for plain backdoors not stated.
- A **KR 2026** paper (Eriksson et al., proceedings.kr.org/2026/28) on QBF base classes "mixes
  affine equations with arbitrary clauses" — the closest phrasing to a hybrid affine+nonlinear
  system found — but is QBF and FPT-algorithmic, not an exact structural parameter.
- The author's own `sb_gauss = 0` for Tseitin is essentially "the pure XOR system *is* its own affine
  base class." Their proposed correction term is literally a **strong backdoor to the affine
  fragment**. That notion exists in the abstract backdoor literature but, importantly, **no exact
  characterization / graph parameter for its size was found anywhere.**

**Single most relevant reference:** Gaspers, Misra, Ordyniak, Szeider, Živný, *Backdoors into
Heterogeneous Classes of SAT and CSP*, JCSS 2017 (arXiv:1509.05725).

---

## Q3. Tseitin + perturbation / nonlinear gadgets (proof complexity)

**Finding: NOT-FOUND for the specific object (Tseitin with some vertex-XOR replaced by a nonlinear
Boolean constraint and the *interpolation* of complexity). Adjacent perturbation results exist but
measure proof size, not a UP-decision-depth / backdoor parameter, and do not vary nonlinearity
position/count as a parameter.**

- **Lifted Tseitin / Res(⊕).** Several recent works compose Tseitin with gadgets: ECCC TR24-128
  (lifting for regular Res(⊕), Maj5 gadget); arXiv:2507.23008 (Res(⊕) lower bounds for Tseitin on
  expanders lifted with inner-product gadgets); arXiv:2402.04364 (ResLin exponential separations).
  These **lift** (substitute each variable by a gadget), the opposite move from **injecting a few
  nonlinear vertex constraints**; and the measure is refutation size, not `dt_UP`/`sb_UP`.
- **Chew, de Colnet, Slivovsky, Szeider — "Hardness of Random Reordered Encodings of Parity for
  Resolution and CDCL"** (AAAI 2024, arXiv:2402.00542): two parity constraints / sums of parities
  with random orderings → exponential resolution. Closest to "perturbed parity," but still pure
  parity, re-encoded, not nonlinear injection.
- **Beyersdorff–Kullmann (arXiv:1310.7627)** and **Gwynne–Kullmann** on XOR representations consider
  variants of two XOR-clauses and "add the XOR of C and D"; hardness-measure framing. Draft with
  "XXX" placeholders; still linear objects.
- **Non-abelian / group Tseitin: NOT-FOUND** with the terms tried (the search returned only
  abelian/mod-q and lifting work). This sub-question appears genuinely under-explored, but the
  negative is low-confidence (specific terms like "Tseitin over groups," "group Res" not exhausted).

**Single most relevant reference:** Chew, de Colnet, Slivovsky, Szeider, *Hardness of Random
Reordered Encodings of Parity for Resolution and CDCL*, AAAI 2024 (arXiv:2402.00542) — the nearest
"perturbed parity" hardness result; note it is still a pure-parity object.

---

## Q4. The specific decisive-information degradation (interpolation linear↔nonlinear; sensitivity blocks UP)

**Finding: NOT-FOUND. No work was found that quantifies how a decision-tree-depth / backdoor measure
interpolates between the linear (graph-characterized, easy) and nonlinear (hard) regimes as
nonlinearity is added, nor a "sensitivity of a constraint blocks unit propagation" formalization.**

- Searches combining (unit-propagation blocked, constraint sensitivity, affine, interpolation,
  correction term) returned only generic backdoor/backbone background (Williams–Gomes–Selman; the
  "constraint gap" / easy-hard-easy literature, Gent–Walsh; Dilkina–Gomes–Sabharwal on propagation
  vs backdoor-size tradeoffs). None formalizes constraint sensitivity as a barrier to UP or an
  interpolation parameter.
- The idea that *propagation strength changes the backdoor* is known (Dilkina–Gomes–Sabharwal 2007/
  2014; the author already cites the UP-vs-Gauss gap). But a parameter that **continuously trades off
  the linear-core graph value against a nonlinear-vertex penalty** — the author's core bet — was not
  found in any form.
- The underlying intuition ("a vertex constraint that is XOR propagates only near saturation; a
  high-sensitivity/nonlinear constraint propagates differently") connects to Boolean function
  sensitivity/certificate complexity, but **no paper tying constraint sensitivity to UP-decision
  depth / backdoor size in a parity system was found.**

**Single most relevant reference:** Dilkina, Gomes, Sabharwal, *Tradeoffs in the Complexity of
Backdoor Detection* (CP 2007; AMAI 2014) — the nearest "propagation power changes the decisive-set
size" result, but with no linear/nonlinear interpolation and no sensitivity formalization.

---

## Matrix

| Sub-question | Verdict | Closest prior work | How the author's question differs |
|---|---|---|---|
| Q1 Almost-XOR-SAT / near-linear | PARTLY-KNOWN | Crowston–Gutin–Jones–Yeo, MaxLin2-almost-all (arXiv:1110.5915) | They count unsatisfied *linear* eqns (MaxSAT-above-guarantee); not nonlinear constraints injected into a linear system; no UP depth, no graph parameter |
| Q2 Backdoor to affine/XOR class | PARTLY-KNOWN | Gaspers–Misra–Ordyniak–Szeider–Živný (arXiv:1509.05725); Eriksson et al. QBF (arXiv:2604.15927) | Affine-CNF backdoor explicitly skipped in SAT; QBF uses separators not cyclomatic/game value; **no exact graph parameter for affine-backdoor size** anywhere |
| Q3 Tseitin + nonlinear perturbation | NOT-FOUND (object); adjacent known | Chew–de Colnet–Slivovsky–Szeider, AAAI 2024; Res(⊕) lifting (TR24-128) | Those *lift* pure parity and measure proof size; none *injects* nonlinear vertices or tracks UP-depth/backdoor as a function of position/count |
| Q4 Linear↔nonlinear interpolation; sensitivity blocks UP | NOT-FOUND | Dilkina–Gomes–Sabharwal (CP 2007) | No interpolation parameter; no constraint-sensitivity-vs-UP formalization found at all |

---

## Verdict on the core bet

**Core bet:** *exact hybrid parameter = `g_forest(linear core) + nonlinear-vertex correction`.*

**Verdict: NOT-FOUND (as an exact result) — open space, with the required ingredients partly known.**

- The **two endpoints** are each (partly) known: the linear endpoint is the author's own Theorem 4.4
  (and `sb_UP ≤ c` is attributable to Laitinen–Junttila–Niemelä CP 2012 and Gwynne–Kullmann LATA
  2014, per the author's own §8.1); the "backdoor to affine" notion for the correction term exists
  abstractly (Gaspers et al.; Eriksson et al.).
- The **interpolation itself** — an exact closed-form or graph parameter combining the linear-core
  search-game value with an additive/structural penalty per nonlinear vertex — was **not found in
  any source.** No paper computes `dt_UP`/`sb_UP`/`sb_gauss` of a mixed XOR+nonlinear Tseitin-style
  system as a function of nonlinear-vertex number and position.

**Single closest prior result:** Gaspers, Misra, Ordyniak, Szeider, Živný, *Backdoors into
Heterogeneous Classes of SAT and CSP* (JCSS 2017, arXiv:1509.05725). It is the closest because it
formalizes exactly "fix a set of variables so each branch falls into a tractable (possibly affine)
base class" and settles detection complexity.

**Exactly how the author's question differs from it:** (1) Gaspers et al. give **FPT
(de)tection complexity**, not an **exact value / closed-form graph parameter**; (2) they explicitly
**exclude affine from the SAT/CNF setting** (footnote: affine CNF "does not correspond naturally");
(3) they do not use **unit-propagation decision depth `dt_UP`** or the **Gaussian-elimination
propagator `sb_gauss`** — the engines the author's degradation is measured against; (4) they have
**no graph-search-game / cyclomatic characterization**, hence no notion of *position* of nonlinear
vertices; (5) they do not study the **linear-core-plus-correction decomposition** at all.

---

## Risk read (honest)

- **Not blocked.** No prior result pre-empts an exact hybrid characterization. The specific objects
  (`dt_UP`, `sb_UP`, `sb_gauss` on XOR-plus-nonlinear-vertex Tseitin systems, as a function of
  nonlinear count/position) appear unstudied. This is genuine open space.
- **Risk 1 — the correction term may collapse to the known abstract backdoor.** If the
  "nonlinear-vertex correction" turns out to be just "a strong backdoor to the affine class," a
  reviewer will say the framing is a rediscovery of heterogeneous backdoors (Gaspers et al.) applied
  to a new base class. Novelty then rests entirely on the **exact / graph-parametric** form, not on
  the concept. The author must deliver an exact parameter, not an FPT statement.
- **Risk 2 — provenance of the linear endpoint.** As the author already flags in §8.1, the static
  upper bound `sb_UP ≤ c` is attributable to prior XOR-propagation-completeness work; the genuinely
  new linear-side content is the *equalities* and the `g_forest` game. The hybrid paper must inherit
  those citations.
- **Risk 3 — low-confidence negatives.** Non-abelian/group Tseitin (Q3) and SMT/pseudo-Boolean
  literature were not exhausted; a hybrid-XOR hardness result could exist there under different
  terminology. Also Scholar/DBLP full-text and the GTT / Gaspers citation graphs were not swept.
- **Upside.** The "sensitivity of a constraint blocks unit propagation" angle (Q4) and the
  position-dependence of nonlinear vertices are the most clearly unclaimed; these are where a
  distinctive contribution is most defensible.

---

## Recommended `ffi` novelty settings

- **Claim HYBRID** (exact hybrid parameter = `g_forest(linear core) + nonlinear-vertex correction`):
  **not-found** — but set with the explicit caveat that the *concept* of a backdoor to the affine
  class is partly-known (Gaspers et al.; Eriksson et al.), so the novel content is the *exact
  value / graph characterization*, not the idea of an affine correction term. If `ffi` has no
  caveat field, downgrade to **partly-known** to be conservative.
- **Claim MECH** (mechanism: nonlinear/high-sensitivity vertex constraints block unit propagation and
  Gaussian elimination, degrading the decisive-information measures): **not-found**. No prior
  formalization of constraint sensitivity as a UP barrier or of the linear↔nonlinear interpolation
  was located. (Still a negative-search result, not proof of novelty.)

---

## Searches that were inconclusive / not exhausted

- "Tseitin over non-abelian groups" / "group Res" / "non-abelian Res(⊕)" — returned only abelian/
  lifting work; **not settled**.
- SMT / pseudo-Boolean / DPLL(T) literature on mixed XOR + nonlinear propagation — not searched in
  depth.
- Google Scholar / DBLP full-text; forward-citation sweeps of Galesi–Talebanfard–Torán and of
  Gaspers–Misra–Ordyniak–Szeider–Živný — **not done** (same gap the author notes in REPORT §8.1).
- Lam–Yue (edge-ranking hardness) full text — not accessed (carried over from REPORT §8.1).
- 2026 TCS WalkSAT-vs-DPLL parity paper — HTTP 403 in the author's earlier run; not re-attempted.

---

### Primary references cited

- Gaspers, Misra, Ordyniak, Szeider, Živný. *Backdoors into Heterogeneous Classes of SAT and CSP.*
  AAAI 2014; JCSS 85 (2017). arXiv:1509.05725.
- Crowston, Gutin, Jones, Yeo. *Parameterized Complexity of Satisfying Almost All Linear Equations
  over F2.* Theory Comput. Syst. arXiv:1110.5915 (FSTTCS 2011 companion arXiv:1104.1135).
- Eriksson, Lagerkvist, Ordyniak, Osipov, Panolan, Rychlicki. *Backdoors for Quantified Boolean
  Formulas.* arXiv:2604.15927 (2026). (Plus KR 2026 companion, proceedings.kr.org/2026/28.)
- Chew, de Colnet, Slivovsky, Szeider. *Hardness of Random Reordered Encodings of Parity for
  Resolution and CDCL.* AAAI 2024. arXiv:2402.00542.
- Dilkina, Gomes, Sabharwal. *Tradeoffs in the Complexity of Backdoor Detection.* CP 2007; AMAI 2014.
- Williams, Gomes, Selman. *Backdoors to Typical Case Complexity.* IJCAI 2003. (Foundational.)
- Laitinen, Junttila, Niemelä. *Extending clause learning SAT solvers with complete parity
  reasoning.* (XOR propagation completeness; arXiv:1207.0988 / CP 2012 line.)
- Res(⊕)/lifted-Tseitin: ECCC TR24-128; arXiv:2507.23008; arXiv:2402.04364 (context for Q3).
