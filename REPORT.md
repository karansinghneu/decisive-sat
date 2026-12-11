# Decisive Information in SAT: A Falsification-First Investigation of K(F)

*Research report, 2026-09-28. Companion code: this directory (`decisive_sat/`, tests in `tests/`,
raw results in `results/`). Every experimental number below is an exact computation (exhaustive
search) on a small instance unless marked otherwise; nothing is estimated or extrapolated.*

*Updated 2026-10-27: a dated note on the new claims that the Exponential Time Hypothesis is false
opens §7, with short pointers in §1 and §7 (Q5) and two new references. Nothing else changed.*

*Updated 2026-11-29: prior-art check and new exact computations (§8.1, new §5.10); corrections to C3
and §9 (bounded degree). Also: new proven statement S5 (treewidth ≤ g_forest), C1 extended to k ≤ 16,
pointers in §1, §4.6 and §5.5, and new references in §10.*

*Updated 2026-11-30: full proof of Theorem 4.4 added (§4.4, replacing the sketch); the implicit
hypothesis "no self-loops" is now stated.*

*Corrections 2026-11-30, after an external review:* the Tseitin twins share only *sign-blind* 1-WL
colours (§1, §4.6, §4.7, §5.7, §7); test count 27, not 17 (§5.2); the backdoor-tree leaf bound
needs *minimum* backdoors (§3); the binary-search bound needs unsatisfiability (§2.2); the degree-0
convention in Theorem 4.4; renaming does not change the statistics of balanced formulas (§4.8); the
NP-hardness corollary is conditional on Lam–Yue and holds for graph input only (§8.1).

*Updated 2026-11-30 (later): conjecture C1 is now **Theorem C1** (§6, with full proof):
`g_forest(C_k × K₂) = 2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉` for every k ≥ 3, and `g_forest(P_L × K₂) =
⌈log₂ L⌉ + ⌈log₂(L/3)⌉` for L ≥ 2. The proof uses a weight (potential) function and a halving
lemma. It was written during an independent audit and has **not yet had an external reader**.
Exact values were recomputed to k = 34 (segments to L = 36) by a second solver written from scratch
(`independent/ladders/`). Pointers updated in §1, §4.6, §5.5, §5.10, §8, §8.1 and §9; S4's lower
bound is superseded.*

*Updated 2026-12-07: new §4.10 extends Theorem 4.4's `sb_gauss = 0` to Tseitin systems with
non-affine ("nonlinear") vertex constraints: when every nonlinear vertex lies on the 2-core,
`sb_gauss ≤ cov(G, W)` (a 2-core edge-covering number), with the single-vertex law
`sb_gauss ≤ min(d_v − 1, c)`. This extension has been **fully machine-checked in Lean 4 / Mathlib
(0 `sorry`s, standard axioms only)**; the Lean development is in [`lean/`](lean/). Honest
scope and a separate negative result (the bound does **not** transfer to Res(⊕) proof size) are stated
in §4.10.*

---

## Contents

1. Executive summary (plain English)
2. Precise formulation: why the literal K(F) fails, and what replaces it
3. Literature map: every close match and exactly how it differs
4. Counterexamples and adversarial constructions
5. Computational experiment and results
6. Strongest surviving conjectures
7. Relationship to P vs NP
8. Novelty assessment
9. A concrete next research problem
10. References (primary sources, with links)

Conventions. `F` is a CNF formula with `n` variables and `m` clauses. A *partial assignment* `ρ`
fixes some variables; `F|ρ` is the simplified formula. A *propagator* `P` is a cheap, sound inference
procedure that looks at `F|ρ` and answers **SAT** (it can certify satisfiable), **CONFLICT** (it can
certify unsatisfiable) or **OPEN**. Unit propagation (UP) is the propagator inside every DPLL/CDCL
solver: whenever a clause has all but one literal false, set the last literal true.

---

## 1. Executive summary (plain English)

**The short answer: once the idea is made precise, it becomes something that already exists, and the
strong form of the hypothesis is false.** The intuition behind it is right that many practical
instances carry far less *effective* information than their variable count suggests. But that
intuition has a name (backdoors), it is about particular instance distributions rather than all
formulas, and it does not give a route to P vs NP.

1. **The literal K(F) is ill-posed.** Whether a fixed formula `F` is satisfiable is a fixed fact.
   It does not depend on any variable's value, so "the variables you must determine before the
   outcome is guaranteed" is zero for every `F`. What *can* depend on variables is whether some
   *reasoning procedure* can **see** the outcome after you fix them. So K is only meaningful
   relative to a stated inference engine `P`:
   * if "all logically forced consequences" means **all** consequences, then `K = 0` for every
     formula. All of the work is hidden inside the word "forced", because deciding what is forced is
     coNP-hard;
   * if it means **no inference**, then K for an unsatisfiable formula is the depth of a
     falsified-clause decision tree, which is **resolution depth**, a classical proof-complexity
     measure;
   * if it means **unit propagation**, then K is the **strong backdoor** of Williams, Gomes and
     Selman (2003). For satisfiable formulas, the natural "certificate" version is their
     (weak) **backdoor**. The adaptive version is a **backdoor tree**, which for unsatisfiable
     formulas is essentially **tree-like resolution**.

2. **The hypothesis fails in the strongest possible sense for unsatisfiable formulas.** For explicit
   polynomial-size families (Tseitin parity formulas on expander graphs, random 3-CNF above the
   threshold, pigeonhole), *every* strategy that fixes variables and then uses unit propagation
   needs Θ(n) decisions. This holds whether the variable set is chosen in advance or adaptively
   (§4.3). The lower bound is a theorem, not an experiment. Some parity formulas need `n−1` of `n`
   variables. On these formulas, unit propagation reveals nothing until all but one variable of a
   constraint is fixed.

3. **K measures the inference engine, not the problem.** The same Tseitin formulas need Θ(n)
   decisions under unit propagation but **zero** under Gaussian elimination, which decides them in
   polynomial time. A large K therefore does not mean a formula is hard. A small K also does not mean
   it can be exploited, because finding a small decisive set is itself hard: W[P]-complete for
   DPLL-style propagation, and automating resolution is NP-hard.

4. **No predictor built from the statistics in the brief can determine K.** Three machine-checked
   constructions:
   * **SAT/UNSAT Tseitin twins** share the entire unsigned variable–clause graph. So every degree,
     connectivity, clustering, spectral and treewidth statistic is identical. They also share every
     per-variable polarity count and their 1-dimensional Weisfeiler–Leman colours on the
     NeuroSAT-style literal–clause graph (the invariant that bounds standard graph neural networks).
     In that graph a literal's sign is not a colour, so it cannot tell `x` from `¬x`. Sign-aware
     colour refinement separates the twins in one round *(correction 2026-11-30)*. They differ only in which clauses carry which sign
     pattern. Yet one is satisfiable and the other is not, and their adaptive K differs:
     k+1 versus Θ(log k) on ladders.
   * **Sign-swap classes.** Formulas that share the unsigned incidence graph, per-variable polarity
     counts and per-clause negation counts have strong backdoors ranging from 2 to 6 at n = 10, and
     the classes contain both SAT and UNSAT members.
   * **Ladder vs expander Tseitin pairs** share every local count statistic and their 1-WL colours,
     yet their adaptive K is Θ(log n) versus Θ(n). Here *global* invariants (treewidth, expansion)
     do differ, and they are exactly the quantities that bound K in theory (§6, S2). So structure is
     not irrelevant. But the structure that matters is global, it is not in the brief's list of
     statistics, and it is itself hard to compute.

   Statistical prediction works *between* families: pooled cross-validated R² is 0.68–0.88 with
   syntactic features. But at fixed family, size and density, syntactic features explain only
   **8–20%** of the instance-to-instance variance, out of sample (§5.4).

5. **What survives:**
   * Auxiliary circuit variables carry no independent information. A strong unit-propagation
     backdoor is at most the number of circuit inputs. This is known, and branching only on inputs
     can be exponentially worse (Järvisalo & Junttila 2009).
   * For unsatisfiable formulas, adaptive decisive depth is sandwiched between resolution width and
     `O(treewidth · log n)`.
   * For Tseitin formulas, static K is exactly the cyclomatic number of the graph, and adaptive K is
     exactly the value of an edge-deletion game. Both are computable exactly, and both facts were
     machine-checked.
   * Adaptivity matters exponentially: static Θ(n) versus adaptive Θ(log n) on ladders and on
     AND-chains. On circular ladders with k rungs the exact values are proved: k + 1 versus
     `2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉` (Theorem C1, §6; added 2026-11-30).

6. **P vs NP.** Proving that K is small for *all* formulas is either **false** (for unit propagation
   or any bounded-width inference) or a **major collapse** (for an arbitrary efficient propagator):
   logarithmic K for every formula would give quasi-polynomial SAT, refuting the Exponential Time
   Hypothesis, and short proofs of unsatisfiability, hence NP = coNP. Proving the opposite, that K
   is large for *every* efficient propagator, would already prove P ≠ NP. The framing adds no new
   leverage in either direction. It is best understood as a vocabulary for *explaining solver
   behaviour*, which is precisely why backdoors were introduced in 2003.
   *(Update 2026-10-27: OpenAI and Anthropic each claim to refute ETH with sub-exponential #3-SAT
   algorithms. These algorithms do not work through small decisive sets, and P vs NP stays open. See §7.)*

7. **Novelty.** The core idea is a rediscovery of backdoors, backbones and decision-tree proof
   complexity. A few small results here may be new, or at least not explicitly stated in the
   literature I checked: the exact Tseitin characterizations, a sharp SAT/UNSAT "twin" asymmetry, and
   a matched-statistics benchmark methodology. They might support a short note after a careful
   prior-art check (§8). §9 gives a concrete, programmer-friendly next problem.
   *(Update 2026-11-29, §8.1 and §5.10. The prior-art search found no known parameter equal to
   `g_forest`. `g_edgeless` is the edge-ranking number, i.e. the treedepth of the line graph L(G).
   Galesi–Talebanfard–Torán apparently do not state this identification, and with their Thm 10 it
   gives: Tseitin resolution depth = edge-ranking number. C1 is now verified exactly for ladders
   k ≤ 16. In all tested graphs with c ≥ 2, `tw ≤ g_forest`; this is now proved (S5, §6).)*
   *(Update 2026-11-30: C1 is now proved for all k, with the closed form
   `2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉` (Theorem C1, §6). The proof has not yet had an external reader.
   Exact values were independently recomputed to k = 34.)*

---

## 2. Precise formulation

### 2.1 Why the literal definition collapses

For fixed `F`, `status(F) ∈ {SAT, UNSAT}` is a constant. The five tasks the brief distinguishes
behave very differently:

| task | quantifier structure | natural "decisive information" | what it is called |
|---|---|---|---|
| A. find a satisfying assignment | ∃ | a model (n bits) or a compressed seed that a decoder expands into a model | search; weak backdoor as a compressed witness |
| B. prove a partial `ρ` extends to a model | ∃ over completions | `ρ` plus a model of `F|ρ`, or a propagator's SAT verdict | NP certificate for `F|ρ` |
| C. prove that no completion of `ρ` exists | ∀ over completions | a refutation of `F|ρ`; a single restriction only | coNP statement about one branch |
| D. decide `status(F)` | one bit | none for an oracle. Otherwise, work done by an algorithm | — |
| E. give a verifiable witness | SAT: ∃; UNSAT: ∀ | SAT: a model. UNSAT: a proof (short proofs for all UNSAT formulas exist iff NP = coNP, by Cook–Reckhow) | certificates and proof systems |

Two observations kill the literal K:

* **"Inevitable regardless of the remaining variables" as a statement about values** means that `F|ρ` is a
  constant function. For an UNSAT `F`, this already holds at `ρ = ∅`, so K = 0. For a SAT `F`, it
  asks for the shortest *implicant*, which is an evaluation notion (certificate complexity) and says
  nothing about how hard `F` is to decide.
* **As a statement about status**, the status of `F|ρ` is always determined, so with an omniscient
  reasoner K = 0. A single restriction `ρ` with `F|ρ` UNSAT (task C) says nothing about `F` as a
  whole. Proving `F` UNSAT requires covering *every* branch, which is a ∀-object (a tree or a cover),
  while proving SAT requires *one* branch, which is an ∃-object. So a single K cannot treat SAT and
  UNSAT symmetrically.

The only non-degenerate reading is: **fixed information makes the outcome *visible to a bounded
reasoner* `P`.**

### 2.2 The replacement: decisive information relative to (query model, verifier)

Fix a sound, monotone propagator `P`. *Sound* means SAT and CONFLICT verdicts are correct.
*Monotone* means that once a partial assignment is decided, every extension of it is decided too;
§5.2 checks this empirically for every propagator used.

| symbol | definition | quantifiers | status |
|---|---|---|---|
| `wb_P(F)` | min \|B\| such that **some** assignment to B makes P report SAT (SAT F only) | ∃B ∃τ | Williams–Gomes–Selman (WGS) "backdoor"; "weak backdoor" in later work |
| `sb_P(F)` | min \|B\| such that **every** assignment to B is decided by P | ∃B ∀τ | WGS "strong backdoor" |
| `dt_P(F)` | min depth of a decision tree whose leaves are decided by P (queries may depend on answers) | adaptive ∀ | backdoor-tree depth; for P = none on UNSAT F, resolution depth |
| `L_P(F)` | min number of leaves of such a tree | adaptive ∀ | backdoor-tree size (Samer–Szeider); tree-like proof size |
| `K_cert,P(F)` | `wb_P` if F is SAT, `sb_P` if UNSAT | NP-style / coNP-style | the certificate reading of K |

Propagators used: `none` (a clause falsified, or all clauses satisfied), `up` (unit propagation),
`fl` (UP plus failed-literal probing), `gauss` (UP plus GF(2) Gaussian elimination on XOR constraints
recovered from the CNF), and two oracles: `semantic-constant` (decides iff `F|ρ` is a constant
function) and `omniscient` (always decides).

**Generalizing "bits of information".** Replace "query a variable" by "query a predicate from a
class Q":

* Q = single variables, P = none: the tree is a tree-like **resolution** refutation (Lovász–Naor–Newman–Wigderson 1995).
* Q = parities (XORs of variables): **parity decision trees**, i.e. tree-like Res(⊕) (Itsykson–Sokolov).
* Q = integer linear inequalities: **Stabbing Planes** (Beame et al. 2018).
* Q = arbitrary predicates: trivial. For unsatisfiable F, `⌈log₂ m⌉` binary-search queries locate a falsified clause (for the decision problem on arbitrary F, `⌈log₂(m+1)⌉`, since "no clause falsified" is also an outcome; corrected 2026-11-30).
* Adding reuse of intermediate conclusions (DAG proofs, clause learning) turns the tree measures into
  general resolution and CDCL.

So "bits of information" is meaningful only relative to a restricted query language, and every
restricted language gives a **known proof system**.

### 2.3 Basic facts (proofs sketched; all checked on thousands of random instances)

* **F1 (the engine matters, monotonically).** If `P'` decides whenever `P` does, every measure for
  `P'` is at most the corresponding one for `P`. With the omniscient oracle, `sb = dt = 0` for every
  formula and `wb = 0` for every satisfiable one. (`wb` is undefined for UNSAT formulas under any
  sound propagator.)
* **F2 (ordering).** For SAT `F`: `wb_P ≤ dt_P ≤ sb_P`. For UNSAT `F`: `dt_P ≤ sb_P`. Always
  `L_P ≤ 2^{dt_P}`. For the semantic-constant oracle, `dt = D(f_F)` (ordinary decision-tree
  complexity) and `wb` is the minimum implicant (SAT only). Both are *evaluation* measures. For every
  UNSAT `F`, `dt = D(f_F) = 0`, and `wb` and the minimum implicant are undefined.
* **F3 (width lower bound; folklore).** If an UNSAT `F` has a decision tree of depth `d` whose
  leaves are refuted by UP, then `F` has a resolution refutation of width at most `d + w(F)`, where
  `w(F)` is the maximum clause width. Sketch: lift each leaf's unit-resolution refutation of `F|τ` to
  a derivation from `F` of a subclause of `¬τ`; every lifted clause has at most `w(F) + |τ|`
  literals; then resolve the leaves together up the tree. Hence
  **`sb_UP(F) ≥ dt_UP(F) ≥ w(F⊢⊥) − w(F)`**. The same holds for any propagator whose refutations
  have bounded width.
* **F4 (circuits).** For a Tseitin-encoded circuit with its output asserted, fixing all inputs lets UP
  evaluate every gate, so `sb_UP ≤ #inputs`. Auxiliary variables carry no information.
* **F5 (treewidth, UNSAT only; folklore).** `dt_none(F) ≤ (tw(F)+1) · ⌈log₂ n⌉ + O(1)` for UNSAT
  `F`, where `tw` is the primal treewidth. Sketch: query a balanced separator bag. Every clause lies
  inside one side, so the restricted formula splits into independent pieces, at least one of which is
  UNSAT, and the tree recurses into it. **There is no SAT analogue.** `∧ᵢ (xᵢ ∨ yᵢ)` has treewidth 1
  but `dt_UP = n/2` and `dt_none = n`, because deciding a satisfiable branch must touch every
  component, whereas a refutation needs only one.

### 2.4 The best surviving version of the hypothesis

> **H\*(P, Q, 𝒟):** for the instance distribution 𝒟 of interest, the P-decision depth (or tree size)
> over Q-queries is much smaller than n, and it can be estimated from cheap structure.

This is well-posed and empirically testable. For P = UP, Q = variables and industrial 𝒟, it is
essentially the WGS backdoor hypothesis, which is supported by their measurements (e.g. `logistics.d`:
12 of 6,783 variables; see §3). Any *universal* form ("for all F") is false for UP and bounded-width
propagators, and for arbitrary P it would be at least as strong as major open problems (§7).

---

## 3. Literature map: close matches and exact differences

| concept (primary source) | what it measures | relation to K(F) | precise difference |
|---|---|---|---|
| **Backbone** (Monasson et al. 1999; formal: WGS 2003) | literals true in *every* model | the "forced consequences of ∅" under complete inference | A property of the solution set, not of a decision procedure; empty/undefined for UNSAT. Computing it is NP-equivalent, hard to approximate (Kilby et al. 2005), and can be "opaque" (Hemaspaandra–Narváez 2017). Backbones and minimum backdoors barely overlap empirically (Kilby et al.). |
| **(Weak) backdoor** (WGS 2003, Def. 2.3) | min B such that ∃τ lets a sub-solver find a model | = `wb_P` | SAT-only, existential. It compresses a witness (task A/E); it does not decide. |
| **Strong backdoor** (WGS 2003, Def. 2.4) | min B such that ∀τ the sub-solver decides | **= `sb_P`: the closest formal match to K** | Static set (not adaptive), relative to a sub-solver with four axioms (trichotomy, polynomial time, trivial solvability, self-reducibility). |
| **Backdoors to tractable classes / deletion backdoors** (Nishimura–Ragde–Szeider 2004; survey Gaspers–Szeider) | sets whose assignment puts F in Horn/2-CNF/... | K with "simplifies to a tractable class" in place of "outcome visible" | The target is membership in a syntactic class; detection is FPT for strong Horn/2-CNF backdoors, W[2]-hard for weak. |
| **Detection complexity** (Szeider 2005) | cost of finding a size-k backdoor | "is the decisive set findable?" | W[P]-complete for UP, pure literal, and UP+PL, weak and strong, even for 3-CNF (restated as Theorems 1 and 3 in Gaspers–Szeider). |
| **Backdoor trees** (Samer–Szeider 2008) | min leaves of a decision tree on backdoor variables | = `L_P` (adaptive) | Counts leaves rather than depth. For a monotone sub-solver such as UP, the *minimum* strong backdoor size `sb` and the *minimum* leaf count `L` satisfy `sb + 1 ≤ L ≤ 2^sb` (corrected 2026-11-30: the bound fails for a non-minimum backdoor). |
| **Backdoor depth / recursive backdoors** (Mählmann–Siebertz–Vigny 2021; Dreier–Ordyniak–Szeider 2024) | adaptive depth with splitting into connected components | ≈ `dt_P` with component splitting | Their Def. 3.1: `srbd = 1 + min_x max_ε srbd(F[x=ε])` if connected, else max over components. Strong detection is FPT (2^{2^{O(k)}}·\|F\|); weak detection is W[2]-hard. Our `dt` does not split components. |
| **Learning-sensitive backdoors** (Dilkina–Gomes–Sabharwal 2009) | backdoors when clauses learned in earlier branches may be reused | K for CDCL rather than DPLL | Can be **exponentially smaller** than strong backdoors w.r.t. UP (their Thm 1). Order of exploration matters (Cor. 1). |
| **Restricted branching** (Järvisalo–Junttila 2009) | CDCL branching only on circuit inputs | "decide only the independent variables" | Can require **exponentially longer** runs than unrestricted branching, so small static information ≠ efficient decisions. |
| **Hardness via generalized unit refutation** (Kullmann 1999, 2004; Beyersdorff–Kullmann; Ansótegui et al. 2008) | the least k such that the level-k generalization `r_k` of UP (`r_1` = UP) refutes F under every instantiation; equals the minimal Horton–Strahler number of tree-like refutations | adaptive K with a *recursive* propagator | A measure for UNSAT formulas. `2^h ≤ tree-like size ≤ (n+1)^h` (Kullmann 2004, Thm 5.14). Hardness ≤ resolution depth. Ansótegui et al. relate it to strong backdoors and cycle-cutsets; their exact inequalities were not verified here. |
| **Unit-refutation / propagation completeness** (del Val 1994; Bordeaux–Marques-Silva 2012) | formulas on which UP detects every UNSAT restriction or every implied literal | classes with K = 0 for every restriction | Compilation targets. Propagation completeness does **not** make weak K small: `∧(xᵢ ∨ yᵢ)` is propagation-complete yet has `wb = n/2`. |
| **Decision-tree complexity D(f), certificate complexity C(f), sensitivity s, block sensitivity bs** (survey: Buhrman–de Wolf 2002; Huang 2019) | queries needed to **evaluate** f on an unknown input | the semantic-constant reading of K | Different problem: evaluation (A-type) rather than satisfiability (D-type). All are 0 on every UNSAT F. Relations `s ≤ bs ≤ C` and `D ≤ C₀C₁` (their Prop. 1, Cor. 2); `bs ≤ s⁴` (Huang). |
| **Search(F) decision trees** (Lovász–Naor–Newman–Wigderson 1995) | depth/size of a tree that finds a falsified clause | **exactly `dt_none` and `L_none` for UNSAT F** | This is tree-like resolution. Their appendix proves that a decision tree for Search(F) "represents a regular resolution process". |
| **Resolution depth, width and size** (Urquhart 2011; Ben-Sasson–Wigderson 2001) | proof resources | lower-bounds every UP-based K (F3) | Linear width lower bounds for Tseitin on expanders and random k-CNF imply linear K. |
| **Tseitin cop-robber games** (Galesi–Talebanfard–Torán 2020) | exact game characterization of width, depth and space for Tseitin | our "edgeless game" (§4.4) is this depth, and equals the edge-ranking number of G (§8.1, added 2026-11-29) | They show width, depth and variable space coincide up to a log factor. Our UP variant changes the win condition to "acyclic" (§4.4). |
| **DPLL/CDCL as proof systems** (Beame–Kautz–Sabharwal 2004; Pipatsrisawat–Darwiche 2011; Atserias–Fichte–Thurley 2011) | runs of solvers as proofs | the right analogue of "K small ⇒ fast" | CDCL with restarts p-simulates resolution (non-constructive decisions, no clause deletion). Randomized CDCL simulates width-k resolution in O(n^{2k+2}) conflicts. |
| **Proof complexity / Cook–Reckhow** (1979) | proof length in any proof system | "UNSAT has small decisive information for every F" | NP = coNP iff some proof system is polynomially bounded. |
| **Automatability** (Alekhnovich–Razborov 2008; Atserias–Müller 2020) | cost of *finding* short proofs | "small K but hard to find" | Resolution and tree-like resolution are not automatizable unless W[P] is tractable. Finding near-shortest resolution proofs is NP-hard. |
| **Treewidth, branch-width, pathwidth** (Freuder 1982; Samer–Szeider 2010; Alekhnovich–Razborov 2011; Ferrara–Pan–Vardi 2005) | structural parameters that bound algorithms | structural *upper bounds* on K for UNSAT (F5) | SAT in `n^{O(1)} 2^{O(branch-width)}`. For Tseitin, formula branch-width = Θ(resolution width) (AR11 Thm 2.12). Bounded treewidth ⇒ bounded resolution width (Atserias–Dalmau 2008). OBDD size O(n·2^{pathwidth}) (FPV05 Thm 2.1). None bounds *static* UP-K: Tseitin formulas on ladders have bounded primal treewidth (their primal graph is essentially the ladder's line graph; exact values 4 and 5 for 3 and 4 rungs), yet static K = n/3 + 1. |
| **Knowledge compilation** (Darwiche 2001; Darwiche–Marquis 2002) | representations where queries are polynomial | "precomputed structure that makes the outcome visible" | Consistency is polynomial for DNNF, but compiling can be exponential. It moves the work, it does not remove it. |
| **Independent support / definability** (Lagniez–Lonca–Marquis 2016; Ivrii–Malik–Meel–Vardi 2016) | a set of variables that determines all others in every model | "effective independent information" in the counting sense | Determines *solutions*, not the *outcome*. Checking definability is one UNSAT call (Padoa); minimality is in DP. For Tseitin it equals our static K (both are the cyclomatic number). |
| **Preprocessing** (Eén–Biere 2005) | variable and clause elimination | removes redundant variables in practice | Operational, not a measure. It explains why raw n overstates information for encoded instances. |
| **Frozen variables and clusters** (Achlioptas–Ricci-Tersenghi 2006) | fraction of variables fixed within a solution cluster | "most variables are determined" | Proven for random k-SAT at high density (≥(1−α)n frozen). This is about SAT solution geometry, not decisions. |
| **Empirical hardness models** (Nudelman et al. 2004; SATzilla 2008) | runtime prediction from ~48–91 features | "predict K from structure" | Close to the feature list in the brief. They predict runtime *statistically* on distributions; nothing in their framework rules out adversarial pairs. |
| **Community structure** (Ansótegui–Giráldez-Cru–Levy 2012; Mull–Fremont–Seshia 2016) | modularity of the variable graph | a candidate predictor | Mull et al. is titled "On the hardness of SAT with community structure"; its construction was not verified here. |
| **Proofdoors** (Singh–Liew–Vinyals–Ganesh 2026) | a proof-decomposition-based "witness of easiness" for CDCL | a 2026 attempt at the same explanatory goal | Not a variable set: decomposes the *proof*, not the assignment space. |
| **GNN / Weisfeiler–Leman limits** (Selsam et al. 2019; Peltonen–Wattenhofer 2026) | what message passing can distinguish | limits of learned structural predictors | Peltonen–Wattenhofer prove that SAT/UNSAT pairs of 3-SAT formulas can be indistinguishable even by the n-WL test (Thm 5.3), and remain so after Θ(n) assignments (Cor. 5.5). |

**Is K, or an equivalent, already formally defined?** Yes, for every non-degenerate reading:

* **Static:** the strong backdoor `sb_P` of WGS 2003, with `P` the UP sub-solver. The verbatim
  definition: *"a nonempty subset V of the variables is a strong backdoor in F for S if for all
  τ: V → {T,F}, S returns a satisfying assignment or concludes unsatisfiability of F[τ]"*.
* **Satisfiable instances, certificate reading:** the WGS (weak) backdoor.
* **Adaptive:** backdoor trees (Samer–Szeider 2008), backdoor depth (Mählmann et al. 2021), and,
  without propagation, the decision-tree complexity of the falsified-clause search problem
  (Lovász et al. 1995), i.e. tree-like resolution.

---

## 4. Counterexamples and adversarial constructions

Each item is either a theorem (proved here or cited) or an exact computation. "Machine-checked" means
it is verified exactly by `tests/` or `results/`.

### 4.1 Degeneracy (breaks the literal definition)

* With complete inference, K = 0 for all F. This is trivially true and uselessly so: checking whether
  a literal is "forced" is coNP-complete.
* With value-inevitability, **every UNSAT F has K = 0** (the function is constant 0). The table in
  §5.3 shows `D(f) = C(f) = s(f) = 0` for pigeonhole, Tseitin, the complete formula and random UNSAT
  3-CNF. Meanwhile their UP-strong backdoors are 3–5 and their resolution depths are 5–7.

### 4.2 K close to n

* **Direct parity** `x₁ ⊕ … ⊕ xₙ = 1` (2^{n−1} clauses of width n):
  `wb_UP = sb_UP = dt_UP = n − 1` (machine-checked for n ≤ 10). Size is exponential in n.
* **Complete formula** (all 2ⁿ full clauses, UNSAT): `sb_UP = dt_UP = n − 1`.
* **Polynomial-size and unbounded width.** Tseitin formulas on d-regular graphs have
  `sb_UP = m(1 − 2/d) + 1` (Theorem 4.4). With d = Θ(log m), size stays polynomial and
  **K/n → 1**. For the satisfiable version, the weak (certificate) K is the same, so even
  *certifying* satisfiability needs a (1 − o(1)) fraction of the variables.
* **Bounded width.** Tseitin on cubic graphs gives K/n → 1/3, and 4-regular gives → 1/2
  (machine-checked: 0.39–0.44 and 0.58–0.60 for n ≤ 18; the excess is the +1 term). Local search
  over UNSAT 3-CNFs with n ≤ 12 (§5.8) never beat the Tseitin construction with the same n, and no
  sampled move improved a Tseitin starting point. Whether some 3-CNF family forces K/n → 1 under UP
  remains open here.

### 4.3 K necessarily linear in n (unconditional)

By F3, `dt_UP(F), sb_UP(F) ≥ w(F⊢⊥) − w(F)`. Known linear width lower bounds then give linear K
for **every** static or adaptive UP-based strategy:

* Tseitin formulas on bounded-degree expanders (Urquhart 1987; Ben-Sasson–Wigderson 2001; exact
  game characterization by Galesi–Talebanfard–Torán 2020);
* random 3-CNF with Δn clauses, for any constant Δ above threshold, with high probability
  (Chvátal–Szemerédi 1988; Ben-Sasson–Wigderson 2001). Linearity for each *fixed* Δ is the standard
  statement of these results; the dependence of the constant on Δ was not checked in the primary text
  (see the caution below);
* pigeonhole PHP(n+1→n) via size (Haken 1985). A UP-tree of depth d yields a tree-like refutation of
  size ≤ 2^d · poly, so `dt_UP ≥ Ω(n)`, i.e. Ω(√N) in terms of the N = n(n+1) variables. Exact small
  values: PHP(5→4) has `sb_UP = 9` and `dt_UP = 6` over 20 variables.

**Caution from our own data:** at the sizes exact search reaches (n ≤ 22), random 3-CNF at density 8
shows `sb_UP ≈ 2–3` (§5.6). A naive experimenter would conclude "K is tiny and constant". The linear
lower bound has a small constant: resolution width for density Δ decays polynomially in Δ, and the
exact exponent is commonly stated as Ω(n/Δ^{1+ε}) for 3-CNF, which I did not verify in the primary
text. **Small-n experiments cannot see this asymptotic behaviour.** That is exactly why the brief's
instruction not to infer theorems from experiments matters.

### 4.4 Theorem (exact Tseitin characterization; proved, and machine-checked)

Let `G` be a connected graph **without self-loops** (parallel edges allowed) with `m` edges and `v`
vertices, and let `T(G, χ)` be the direct CNF encoding of "at every vertex, the XOR of incident edge variables equals χ(vertex)": one
variable per edge, and for each vertex of degree d ≥ 1 the 2^{d−1} clauses that forbid the
wrong-parity assignments of its d incident edges. A vertex of degree 0 contributes the empty clause
if its charge is 1 and nothing otherwise; this matters only for G = K₁, the one connected graph with
such a vertex (convention made explicit 2026-11-30, as in `generators.tseitin`). Let `c = m − v + 1` be the cyclomatic number. Then:

1. `sb_UP(T(G, χ)) = c` for **every** charge χ, satisfiable or not, and regardless of expansion.
2. For even total charge (SAT): `wb_UP = dt_UP = c` and the minimum independent support is `c`.
3. For odd total charge (UNSAT): `dt_UP = g_forest(G)` and `dt_none = g_edgeless(G)`. Here
   `g_forest` is the value of this game: *the searcher deletes one edge per move; whenever the
   robber's component splits, the robber picks a side; the searcher wins when the robber's component
   is acyclic.* `g_edgeless` is the same game won only when the component has no edges; that is the
   resolution-depth game of Galesi–Talebanfard–Torán.
4. `sb = dt = 0` for `P = UP + Gaussian elimination`, for both charges.
5. For `c ≥ 1`: `1 + ⌈log₂ c⌉ ≤ g_forest(G) ≤ c`. For a tree (`c = 0`), `g_forest = 0`.

*(2026-11-30: "without self-loops" was added. It was implicit: `generators.tseitin` builds the
formula from a simple `networkx.Graph`. A loop would count as a cycle in `c`, but its variable cancels
out of its vertex's XOR, so it is not a real query. The proof below needs only looplessness, so it
also covers multigraphs. As in `CNF.build`, duplicate clauses are merged.)*

*Proof (added 2026-11-30; it replaces the earlier sketch).*

**Conventions.**
* A partial assignment `α` fixes some edge variables; all variables are edges. `H_α` is the graph
  `(V, E ∖ dom α)` of unassigned edges, with **all** vertices kept. The *residual charge* is
  `χ_α(x) = χ(x) ⊕ (⊕ of α(e) over assigned edges e at x)`. For a vertex set U,
  `χ_α(U) = ⊕_{x∈U} χ_α(x)`. A component K of `H_α` is *odd* if `χ_α(K) = 1`, and *cyclic* if it
  contains a cycle (otherwise it is a tree; an isolated vertex is a tree).
* *Charge identity.* For a component K of `H_α`, `χ_α(K) = χ(K) ⊕ (⊕ of α(e) over e ∈ δ(K))`,
  where δ(K) is the set of edges of G with exactly one endpoint in K. Edges with both ends in K
  contribute twice, and every edge of δ(K) is assigned, since otherwise it would join K to another
  component. Two consequences:
  * The charges of all components of `H_α` add up to `χ(V)`. So for odd total charge, `H_α` always
    has an odd component.
  * If `H_α` has an odd component K, no extension of `α` satisfies `T(G, χ)`. Adding the vertex
    equations over K, every unassigned edge inside K occurs twice, so the sum is `0 = χ_α(K) = 1`.
* *UP.* Repeat: if some clause is falsified, stop with CONFLICT. Otherwise, if some clause is unit,
  make its free literal true. Otherwise stop with SAT if every clause is satisfied, and with OPEN if
  not. (This is `_unit_propagate` in `propagation.py`.) `P = none` reports CONFLICT iff some clause is
  falsified and SAT iff every clause is satisfied.
* *Measures.* A leaf of a decision tree is *decided* when P, run on the assignment along its path,
  reports SAT or CONFLICT. Without loss of generality no edge is queried twice on a path. A strong
  backdoor is a set B such that P decides every assignment τ : B → {0,1}. The exact searches in
  `measures.py` instead branch from UP-closed states; the remark at the end of the proof shows that
  this gives the same values.
* *Game.* By backward induction the game in item 3 has the recursive value used in S5 (§6):
  `g(H) = max` over the components C of H, `g(C) = 0` if C is a tree, and otherwise
  `g(C) = 1 + min_{e ∈ E(C)} g(C − e)`. Moves outside the robber's component are wasted, and the
  robber's choice after a split is the max. More generally, for a class W of connected graphs that
  contains every one-vertex graph, `g_W` is defined in the same way with "C is a tree" replaced by
  "C ∈ W". Then `g_forest = g_W` for W = trees, and `g_edgeless = g_W` for W = one-vertex graphs.
  In every case `g_W(C) = 0` iff C ∈ W, and `g_W(C − e) ≥ g_W(C) − 1` for every edge e of C.

**Residual clauses.** Fix α and a vertex x. Let `U_x` be the set of its unassigned edges, and
`d = |U_x|`. The clause of x that forbids the pattern b on its edges is satisfied by α iff α disagrees
with b on an assigned edge. So the clauses of x not yet satisfied correspond exactly to the patterns
on `U_x` of parity `≠ χ_α(x)`. In other words, the residual of x is the complete CNF of
`⊕_{e∈U_x} x_e = χ_α(x)`. Hence:
* if d = 0, x has a falsified clause iff `χ_α(x) = 1`, and otherwise all its clauses are satisfied;
* if d = 1, with `U_x = {e}`, x has exactly one unsatisfied clause, the unit clause `x_e = χ_α(x)`;
* if d ≥ 2, x has 2^{d−1} ≥ 2 unsatisfied clauses, each with d ≥ 2 free literals, so none is unit or
  falsified.

So a clause is falsified iff some isolated vertex of `H_α` has residual charge 1, and a clause is unit
iff some vertex has degree 1 in `H_α`. All clauses are satisfied iff `H_α` has no edges and every
residual charge is 0.

**Lemma A (UP on Tseitin).** For every α, UP on `T(G, χ)|α`, in any order of unit steps:
* (a) reports CONFLICT iff some **tree** component of `H_α` is odd;
* (b) reports SAT iff every component of `H_α` is an even tree;
* (c) otherwise reports OPEN. In that case it leaves exactly the edges of the 2-core of `H_α`
  unassigned. In the final state β, each cyclic component K of `H_α` yields exactly one non-trivial
  component of `H_β`, namely the 2-core of K, with charge `χ_α(K)`. Every other vertex is isolated
  with residual charge 0.

*Proof.* By the table above, a UP step picks a vertex y of degree 1 in the current `H` with edge
`yz`, and sets `x_{yz} := χ(y)`, where χ is the current residual charge. Then y becomes isolated with
charge 0, and z's charge becomes `χ(z) ⊕ χ(y)`. Call this *peeling* y. Fix a component K₀ of `H_α`.
Peeling a degree-1 vertex off a connected graph leaves it connected, removes one vertex and one edge,
and preserves the charge sum. So by induction on the number of steps, at every moment K₀ consists of:
* vertices peeled so far, each isolated with charge 0 (they are never touched again), and
* one connected *remainder* `R(K₀)`, with `χ(R(K₀)) = χ_α(K₀)` and the same cyclomatic number as K₀.

Every degree-1 vertex lies in some remainder, so this accounts for every step.
* If some tree component K₀ is odd: UP terminates, because each step assigns a variable. If it
  stopped without a falsified clause, there would be no degree-1 vertex. Then `R(K₀)` would be a tree
  with no leaf, i.e. a single isolated vertex with charge 1, which is a falsified clause. So UP
  reports CONFLICT.
* If no tree component is odd: an isolated vertex at any moment is either a peeled vertex (charge 0)
  or the one-vertex remainder of a tree component, whose charge is `χ_α(K₀) = 0`. A cyclic remainder
  keeps a cycle and is never a single vertex. So no clause is ever falsified, and UP runs until no
  vertex has degree 1.
  * If every component is a tree, every remainder ends as a single vertex, so no edge is left and
    every charge is 0. UP reports SAT.
  * If some component is cyclic, its remainder keeps an edge, so some clause is unsatisfied and UP
    reports OPEN.
* The final remainders have minimum degree ≥ 2, so they lie inside the 2-core. Conversely, no
  2-core edge is ever peeled: while the 2-core is intact, each of its vertices has degree ≥ 2. So the
  unassigned edges are exactly the 2-core edges, and the remainder of a cyclic K₀ is its 2-core,
  which is connected. ∎

**Lemma N (no propagation).** For P = none and odd total charge, P reports CONFLICT on α iff some
one-vertex component of `H_α` is odd. It never reports SAT. *Proof.* This is the table above; SAT
would need all residual charges to be 0, but they add up to `χ(V) = 1`. ∎

**Lemma P (parity realization).** Let F ⊆ E, and let K₁, …, K_r be the components of `(V, E ∖ F)`.
For every target `t ∈ {0,1}^r` with `⊕ t_i = χ(V)`, some τ : F → {0,1} gives `χ_τ(K_i) = t_i` for
all i. *Proof.* Contract each K_i to a node. Because G is connected, the resulting multigraph Q on r
nodes, whose edges are the edges of F between different components, is connected. Fix a spanning
tree of Q, and set every other F-edge to 0. By the charge identity we need
`⊕_{e∈δ(K_i)} τ(e) = s_i := t_i ⊕ χ(K_i)`, where `⊕ s_i = 0`. Repeatedly take a leaf K_i of the
remaining tree. Give its tree edge the value `s_i`, add `s_i` to the requirement of its neighbour,
and delete the leaf. This preserves `⊕ s = 0`. The last node is left with requirement 0, which it
meets with no edges left. ∎

**Lemma G (pendant edges do not matter).** If y has degree 1 in a connected graph C, then
`g(C) = g(C − y)`. *Proof.* By induction on |E(C)|. Subgraph monotonicity (S5) gives
`g(C − y) ≤ g(C)`. If `C − y` is a tree, so is C. Otherwise pick f with
`g(C − y) = 1 + g(C − y − f)`. The components of `C − f` are those of `C − y − f`, except that y
hangs as a pendant vertex on one of them, so by induction `g(C − f) = g(C − y − f)`. Hence
`g(C) ≤ 1 + g(C − f) = g(C − y)`. ∎

**Part 1 (`sb_UP = c`).**
* *Upper bound.* Let S be a spanning tree and `B = E ∖ E(S)`, so |B| = c. For every τ on B,
  `H_τ = (V, E(S))` is one tree component with charge χ(V). By Lemma A, UP reports CONFLICT if χ(V)
  is odd and SAT if it is even.
* *Lower bound.* If |B| < c, then `(V, E ∖ B)` has more than v − 1 edges, so it contains a cyclic
  component K*. Lemma P gives τ on B that makes every component other than K* even, and puts the
  total parity χ(V) on K*. By Lemma A(c), UP reports OPEN on τ, so B is not a strong backdoor.

**Part 2 (even total charge).**
* *`wb_UP = c`.* By Lemma A(b), UP reports SAT on τ only if `H_τ` is a forest, i.e.
  `m − |dom τ| ≤ v − 1`, i.e. `|dom τ| ≥ c`. The spanning-tree complement with any values reaches SAT.
* *`dt_UP = c`.* Querying B from Part 1 in a fixed order gives a tree of depth c whose leaves are
  all decided, so `dt_UP ≤ c`. Conversely, take any tree whose leaves are all decided. The formula
  has a model (any SAT leaf of the Part-1 tree yields one), and following a model σ from the root
  reaches a leaf ℓ with `τ_ℓ ⊆ σ`. If UP reported CONFLICT at ℓ, `H_{τ_ℓ}` would have an odd component
  (Lemma A(a)), and then no extension of `τ_ℓ` would be a model. So ℓ is a SAT leaf, and its depth is
  ≥ |τ_ℓ| ≥ `wb_UP` = c.
* *Independent support c.* Every τ on B extends to exactly one model. It extends to at least one,
  because UP reaches SAT with a full satisfying assignment. It extends to at most one, because every
  UP step is forced in every model extending the current assignment. So there are exactly 2^c models,
  and B is an independent support of size c. Any independent support I maps the 2^c models
  injectively into {0,1}^I, so |I| ≥ c.

**Part 3 (odd total charge).** We prove `dt_P = g_W(G)` for any propagator P with this property:
*P reports CONFLICT on α iff some odd component of `H_α` lies in W, and it never reports SAT.* For
P = UP and W = trees, this is Lemma A(a). UP never reports SAT, because by Lemma A(b) that would
need every component to be even, while the component charges add up to 1. For P = none and
W = one-vertex graphs, it is Lemma N. This gives both identities of item 3.
* *Lower bound (adversary).* The adversary keeps this invariant for the current path assignment τ:
  `H_τ` has exactly one odd component `K_τ`, and `g_W(K_τ) ≥ g_W(G) − |τ|`. It holds at the root,
  because `H_∅ = G` is connected with charge 1. Suppose the tree queries an edge e ∉ dom τ, and let K'
  be the component of `H_τ` that contains e. Every edge outside dom τ is allowed, including one that
  UP has already forced; the argument never looks at the propagated state.
  * *K' is even and e is not a bridge of K'.* Answer 0. The vertex sets and charges of the components
    do not change.
  * *K' is even and e is a bridge.* `K' − e = A ∪ B`, and `χ_τ(A) = χ_τ(B)`. Answer `b = χ_τ(A)`.
    Both sides become even, and `K_τ` is untouched.
  * *K' = K_τ and e is not a bridge.* Answer 0. `K_τ − e` is connected and odd, and
    `g_W(K_τ − e) ≥ g_W(K_τ) − 1`.
  * *K' = K_τ and e is a bridge.* Let S be the side of `K_τ − e` with the larger `g_W`, so
    `g_W(S) = g_W(K_τ − e) ≥ g_W(K_τ) − 1`. Answer b so that `χ_τ(S) ⊕ b = 1`. The other side becomes
    even, since the two sides add up to `χ_τ(K_τ) = 1`.

  Follow the adversary's answers to a leaf ℓ. The leaf is decided, so it is a CONFLICT, and some odd
  component lies in W. By the invariant that component is `K_{τ_ℓ}`, so
  `0 = g_W(K_{τ_ℓ}) ≥ g_W(G) − |τ_ℓ|`. Hence every decision tree has depth ≥ `g_W(G)`.
* *Upper bound (searcher).* We show, by induction on |E(K)|, that for every τ and every odd
  component K of `H_τ`, some tree of depth ≤ `g_W(K)` that queries only edges of K has every leaf a
  P-CONFLICT.
  * If K ∈ W, P already reports CONFLICT on τ (depth 0).
  * Otherwise query an edge e with `g_W(K) = 1 + g_W(K − e)`. For either answer b, `K − e` contains an
    odd component `K_b` of `H_{τ∪{e=b}}`. If e is not a bridge, `K_b = K − e`. If it is a bridge,
    `K_b` is the side whose charge becomes 1, because the two sides add up to 1. Then
    `g_W(K_b) ≤ g_W(K − e) = g_W(K) − 1`, and the induction hypothesis applies to `K_b`.

  With τ = ∅ and K = G this gives depth ≤ `g_W(G)`. ∎

**Part 4 (UP + Gaussian elimination).** Every edge has two distinct endpoints. So two vertices x, y
have the same set of incident edges only if every edge at either of them joins x and y, i.e. G
consists of x, y and parallel edges between them. In that case, if χ(x) = χ(y), the two constraints
are identical (and their clauses are merged), and otherwise they are both detected. In every case
`detect_xor_constraints` (which groups the clauses by variable set and accepts complete parity
classes) recovers a set of XOR rows equivalent to the v vertex equations, and every clause is an XOR
clause. The reduction in `GaussUnitPropagation._gauss` reduces each row against the pivots found so
far, so it finds a row `0 = 1` iff the system is inconsistent. The sum of all vertex rows has every
edge twice, so the system reads `0 = χ(V)`.
* For odd charge, the propagator reports CONFLICT at the root.
* For even charge the system is consistent. G is connected, so the incidence matrix has rank v − 1,
  and this sum is the only dependency. With no non-XOR clauses, the propagator reports SAT at the root.
* A one-vertex G has no edges, so UP decides it at once (empty clause or no clauses).

So `sb = dt = 0`.

**Part 5.** Write `c(C)` for the cyclomatic number of a connected C.
* *Trees.* `g(C) = 0` iff C is a tree, by definition.
* *Upper bound.* If C is not a tree, pick an edge e on a cycle. Then `C − e` is connected with
  cyclomatic number `c − 1`, so by induction `g(C) ≤ 1 + (c − 1) = c`.
* *Lower bound,* by induction on |E(C)| for c ≥ 1. Take an optimal e, so `g(C) = 1 + g(C − e)`.
  * If e is not a bridge, `C − e` is connected with cyclomatic number `c − 1`. For c = 1 the claim is
    `g ≥ 1`, which is trivial. For c ≥ 2, `g(C) ≥ 2 + ⌈log₂(c − 1)⌉ ≥ 1 + ⌈log₂ c⌉`, because
    `c ≤ 2(c − 1)`.
  * If e is a bridge, `C − e = A ∪ B` with `c(A) + c(B) = c`. Say `c(A) ≥ ⌈c/2⌉ ≥ 1`. Then
    `g(C) ≥ 1 + g(A) ≥ 2 + ⌈log₂⌈c/2⌉⌉`, and `⌈log₂⌈c/2⌉⌉ = ⌈log₂ c⌉ − 1` for c ≥ 2. For c = 1,
    `g(C) ≥ 2`. ∎

*Remark (the code's convention).* `adaptive_depth`, `weak_backdoor` and `is_strong_backdoor` do not
keep the path assignment τ. They keep its UP closure β = cl(τ), and branch by running UP on
`β ∪ {e = b}`. A query of an edge already fixed in β returns β itself for the forced value, and
CONFLICT for the other value. This computes the same quantities as the path semantics, by two
standard facts about UP.
* *Fixpoint property.* Suppose a run of UP from α derives ℓ₁, …, ℓ_k, and α' ⊇ α. Then every run
  from α' either reports CONFLICT, or ends with all ℓ_i set. To see this, take the first ℓ_i not set
  at the end. Every other literal of the clause that derived ℓ_i is false, so that clause is unit if
  var(ℓ_i) is free, and falsified if var(ℓ_i) was set the other way. Both are impossible at a
  conflict-free end. In particular, if α' sets some ℓ_i the other way, the run reports CONFLICT.
* *Confluence.* Applying the fixpoint property with α' = α to two runs shows that the status and the
  final assignment do not depend on the order of unit steps. A conflicting run's falsified clause
  would also be falsified at the end of any conflict-free run.

Hence:
* for σ consistent with β, UP on `τ ∪ σ` and on `β ∪ σ` give the same status and closure;
* for σ that contradicts β, UP on `τ ∪ σ` reports CONFLICT, as the code assumes.

So every decision tree or backdoor check in one convention translates into the other, with the same
depth or set and the same leaf statuses. Lemma A(c) and Lemma G add the graph picture of this. The
closed state keeps only the 2-cores, the robber's component in the closed state is the 2-core of
`K_τ`, and it has the same charge and the same `g_forest`.

*Machine checks.* All equalities are cross-checked against brute-force CNF search in
`tests/test_core.py` and `tests/test_tseitin_game.py`, on cycles, K₄, prisms, ladders, grids, the
Petersen graph, random cubic graphs, random sparse graphs and XOR-miters. Lemmas A and N, including
the 2-core claim in A(c), were also checked against the repository's propagators on every partial
assignment of 8 small graphs (165,240 cases, 0 failures; `tests/test_tseitin_game.py` keeps a fast
subset). Lemma P was checked on every edge subset of the same graphs.

### 4.5 Local propagation reveals nothing; shallow but decision-hungry; deep but decision-free

* **Nothing revealed.** In Tseitin and parity formulas, UP fires only when all but one variable of a
  constraint is fixed. The census records a mean single-decision UP gain of **0** for every Tseitin
  instance on a regular graph and for every parity and complete formula, while their K/n is
  0.39–0.89. Tseitin grids differ only because their corner vertices have degree 2.
* **Shallow, many decisions.** Every CNF has depth 2. The circuit families make depth meaningful. A
  **balanced XOR tree** (depth ⌈log₂ n⌉) and an **XOR chain** (depth n−1) have *identical*
  `wb = sb = dt = n − 1`. Depth is irrelevant to K.
* **Deep, few decisions.** Implication chains and pebbling pyramids (Horn, depth up to n) have
  `sb_UP = dt_UP = 0`: UP refutes them outright. An **AND-chain** of depth n−1 asserted false has
  `wb_UP = 1`.

### 4.6 Identical statistics, radically different K (machine-checked)

What exactly is matched matters, so each construction states its invariants.

* **Tseitin twins** (same graph, odd vs even charge).
  * *Identical:* the unsigned variable–clause graph, hence every unsigned structural invariant, local
    or global (degrees, clustering, spectral gap, treewidth, expansion); per-variable polarity counts
    (4+/4− per variable on cubic graphs); 1-WL colours of the sign-blind literal–clause graph
    (`features.literal_clause_graph`: positive and negative literals both have colour `lit`).
    *Correction 2026-11-30:* with sign-aware initial colours, one round separates them. At the
    flipped vertex, the clauses forbid patterns with an even number of negations for χ = 1 and an
    odd number for χ = 0.
  * *Different:* only the multiset of per-clause sign patterns. That multiset reveals the charge
    parity for cubic graphs, a reminder that "superficial statistics" must be specified precisely.
  * *Outcome:* one twin is SAT, one is UNSAT. Static K is equal (= c). Adaptive UP-K differs:
    `dt_UP(even) = c` while `dt_UP(odd) = g_forest(G)`. On circular ladders with k rungs this is
    **k+1 versus 2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉ = 2 log₂ k + O(1)**, for every k ≥ 3 (Theorem C1, §6,
    proved 2026-11-30; exact search agrees for k ≤ 34, §5.5).
* **Ladder vs expander.** `T(circular ladder C_k × K₂, odd)` versus `T(random cubic graph on 2k
  vertices, odd)`, on non-isomorphic graphs.
  * *Identical:* the coarse count signature, i.e. sizes, clause widths, per-variable polarity
    counts, per-clause sign profiles and the primal degree sequence; also the 1-WL hash (verified for
    k = 4, 5, 6, 8, 10).
  * *Different:* global graph invariants. For example, clustering is 0.33 vs 0.43, spectral gap is
    0.35 vs 0.28, and the treewidth upper bound is 5 vs 4 at k = 5.
  * *Outcome:* static K is identical (k+1). Adaptive K is **Θ(log k) versus Θ(k)**: the ladder value
    is exact (Theorem C1, §6), and the expander lower bound is F3 plus expander width lower
    bounds. Resolution size is polynomial versus exponential. The pair therefore refutes predictors
    built from *local counts*, not predictors built from global parameters such as treewidth or
    expansion. Those are exactly the parameters theory ties to adaptive K (S2), and they are hard to
    compute exactly.
* **XOR-chain miters.** Two parity chains read the same inputs in different orders, and the formula
  asserts that they differ (UNSAT). A shifted-ladder order and a random order are chosen so that the
  coarse count signatures are **identical**. Their 1-WL colours differ at some sizes, and their
  global invariants differ. The exact
  adaptive UP depth separates them as input count grows: 7 vs 9 and 7 vs 10 for two random orders at
  12 inputs (§5.5). The circuits are the *same function*; only the wiring differs.
* **Statistic-preserving sign swaps.** The swap keeps the unsigned incidence graph (hence every
  unsigned structural invariant), every variable's (positive, negative) counts, and every clause's
  number of negations exactly fixed. Hill climbing inside one such class on random 3-CNF moves the
  exact strong UP-backdoor across its whole range (**2 to 6 at n = 10**), and some classes contain
  both SAT and UNSAT formulas (§5.7).

### 4.7 Any structural predictor can be defeated

* **Formal (indistinguishability).** If `F₁` and `F₂` agree on an invariant `I`, any predictor
  `g(I(F))` errs by at least `|K(F₁) − K(F₂)|/2` on one of them.
  * The twins and sign-swap classes of §4.6 give such pairs for *every* invariant of the unsigned
    formula structure together with polarity counts. The twins also match on sign-blind 1-WL colours
    (not on sign-aware ones; correction 2026-11-30).
  * Peltonen–Wattenhofer (2026) give SAT/UNSAT pairs indistinguishable even by n-WL.
  * Predictors that use global parameters of the *signed* formula are not ruled out by these pairs.
    They are constrained by the complexity arguments below instead.
* **Complexity.** `wb_P(F) < ∞` iff F is SAT, so computing weak K exactly solves SAT. Detecting a
  UP-backdoor of size k is W[P]-complete (Szeider 2005). No polynomial-time exact predictor exists
  unless P = NP.
* **Encoding attacks** (each machine-checked in the census):
  * **renaming** (permuting variables and flipping polarities) can change polarity statistics, but it
    leaves every K unchanged. It has no effect on the statistics of balanced formulas such as cubic
    Tseitin (4+/4− per variable), so it is only an attack on unbalanced ones (corrected 2026-11-30);
  * **equivalence padding** multiplies n but leaves K fixed, so K/n → 0 artificially;
  * **irrelevant variables** do the same;
  * an **escape hatch** (add a fresh `y` to every clause) gives `wb = D(f) = 1` but `sb` equal to
    the hard core's `sb` plus 1;
  * **a disjoint union with a tiny UNSAT core** makes `sb` small however hard the rest of the
    formula is.
* **Empirical.** In the census, a ridge regressor trained on all other families extrapolates badly
  to new constructions:
  * escape-hatch formulas: mean absolute error 0.36 in K/n (true 0.09, predicted 0.44);
  * pebbling: 0.16 (true 0).

  At fixed family, size and density, syntactic features explain only 8–20% of the variance out of
  sample (§5.4).

### 4.8 Large K but easy; small K but hard to find

* **Large K, easy.** XOR systems and Tseitin formulas (Gaussian elimination: K_gauss = 0; linear
  under UP); disjoint pairs (`wb = n/2`, but trivial by pure literals); satisfiable 2-CNF.
  CryptoMiniSat's authors report linear systems with ~80 guessed variables that Gaussian elimination
  solves "in less than 2^20 operations" (Soos et al. 2009).
* **Small K, hard to find.** W[P]-completeness of UP-backdoor detection; NP-hardness of automating
  resolution (Atserias–Müller 2020); non-automatizability of tree-like resolution unless W[P] is
  tractable (Alekhnovich–Razborov 2008); hard-to-approximate and "opaque" backbones (Kilby et al.
  2005; Hemaspaandra–Narváez 2017).

### 4.9 Static vs adaptive, and SAT vs UNSAT, asymmetries

* **AND-chain asserted false:** `sb_UP` = inputs − 1 (exact up to 16 inputs), but
  `dt_UP = 2, 3, 3, 4, 4, 4, 5, 5, 5` for 4, 6, 8, 10, 12, 16, 20, 24, 32 inputs
  (`results/extras_summary.md`). That is roughly `log₂ n` (exact values), an exponential gap on a
  trivially satisfiable formula.
* **Ladders:** static Θ(n) vs adaptive Θ(log n) (§5.5).
* In the literature, learning-sensitive backdoors are exponentially smaller than strong ones
  (Dilkina et al. 2009) and restricted branching can be exponentially worse (Järvisalo–Junttila 2009).
* **SAT is not easier than UNSAT under UP-depth.** The satisfiable Tseitin twin needs `c` adaptive
  decisions, while its unsatisfiable twin on a ladder needs only O(log c). Refutation can localize to
  one bad region; certification of satisfaction must touch every region.

### 4.10 Extension: nonlinear perturbation of the parity system (proved; machine-checked in Lean)

Theorem 4.4 characterises the *pure* parity system, where `sb_gauss = 0` because the whole formula is
one GF(2) system that Gaussian elimination decides. What happens when a *few of the vertex constraints
are not parities*? Replace the XOR at a chosen set `W ⊆ V` of vertices by an arbitrary **non-affine**
Boolean function of that vertex's incident edges, keeping the direct ("forbid") CNF encoding and the
same edge variables; call the result `T(G, χ, W)` (so `T(G, χ, ∅)` is the Tseitin formula of §4.4).
This is the natural "a puzzle whose rules are *mostly* linear" object. Write `C` for the 2-core edge
set, `d_v` for the number of `v`'s incident edges in `C`, and define the **2-core covering number**

> `cov(G, W) = min { |S| : S ⊆ C and every v ∈ W has ≤ 1 incident 2-core edge outside S }`

(equivalently, `S` deletes `≥ d_v − 1` of each nonlinear vertex's `d_v` incident 2-core edges). The
engine is UP + GF(2) Gaussian elimination, and `sb_gauss` is its strong-backdoor number as in §4.4 Part 4.

> **Theorem 4.10 (2-core cover bound).** If every nonlinear vertex lies on the 2-core
> (`W ⊆ V(2\text{-core})`), then `sb_gauss(T(G, χ, W)) ≤ cov(G, W)` for every charge `χ`, in the direct
> encoding. (The case `W = ∅` recovers `sb_gauss = 0` of Theorem 4.4.)
>
> **Corollary 4.10 (one nonlinear vertex).** For `W = {v}` with `v` on the 2-core,
> `cov(G, {v}) = d_v − 1`, so `sb_gauss ≤ d_v − 1`; and for connected `G`, `sb_gauss ≤ min(d_v − 1, c)`.

The mechanism is Lemma 4.4-style peeling plus a local criterion: at a conflict-free UP fixpoint every
surviving clause sits at a vertex of free degree `≥ 2`; fixing `cov(G, W)` edges forces every nonlinear
vertex down to free degree `≤ 1` (where its residual is affine), after which Gaussian elimination
decides the branch. A single nonlinear 2-core vertex of degree `d` therefore makes `min(d − 1, c)`
Gaussian-backdoor variables *decisive* — the first point at which the pure-parity `sb_gauss = 0`
breaks.

**Machine-checked.** Theorem 4.10 and Corollary 4.10, with their kernels (the affine-residual
criterion and the hanging-tree peeling lemma), are formalised in Lean 4 + Mathlib with **zero
`sorry`s**; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. The formalisation
found no error, and in particular confirmed the one step the pencil proof flagged as least certain (the
simple-graph distinctness of free-edge sets). The development (`lean/`) also builds, from
scratch, a 2-core peeling API and a forest-leaf lemma (`IsAcyclic.exists_degree_one`) that Mathlib
lacks, both candidates for upstreaming.

**Honest scope (three caveats).**
1. *The 2-core hypothesis is necessary.* Without `W ⊆ V(2\text{-core})` the bound is false: a nonlinear
   vertex on a hanging tree can go vacuous and "strand" an edge, so neither `cov` nor `c` bounds
   `sb_gauss` in general (explicit witnesses: a two-triangles-plus-tail graph with `sb_gauss = 2 > 1`,
   and a 4-edge path of AND-vertices with `sb_gauss = 1 > 0`).
2. *Encoding-specific.* The proof uses the direct (no-auxiliary-variable) encoding; under an
   auxiliary-variable gate encoding the auxiliary variables carry their own obstructions and the bound
   need not survive.
3. *This bounds decisive information, not proof size.* `sb_gauss`/`cov` bound the size of a
   **backdoor** (a decisive set), not the length of a Res(⊕) refutation (= a CDCL + Gaussian-elimination
   solver), and the two come apart. When the nonlinear structure is *small* — residual projection
   dimension `D(G, W) = O(log n)`, e.g. `O(1)` nonlinear vertices — `T(G, χ, W)` has polynomial-size
   Res(⊕) refutations despite large `cov` (friendship graph: `cov = 2k − 1` but `D = k`). But
   perturbation is **not** uniformly easy: a full stifling lift `Ts_G ∘ g` (each edge replaced, in the
   direct encoding, by a constant-size non-affine gadget — itself a bounded-degree *multigraph*
   perturbation) needs tree-like Res(⊕) size `2^{Θ(g_edgeless(G))}`, i.e. `2^{Θ(n)}` on expanders,
   where `g_edgeless` is this report's edge-ranking / line-graph-treedepth parameter (§4.4(3), §8.1).
   So the decisive parameter governing *tree-like* Res(⊕) hardness of lifted/perturbed Tseitin is
   `g_edgeless` (= `dt_none`), not `cov` — and "lifting" is a special case of perturbation, not a
   separate regime. Theorem 4.10 is therefore a statement about *decisive information* in the sense of
   this report, consistent with §4.8's "large K but easy", and must **not** be read as a proof-complexity
   hardness claim either way. (The tree-like lower bound specializes Chattopadhyay–Mande–Sanyal–Sherif,
   ITCS 2023, Thm 1.2 in the arXiv version arXiv:2211.17214; whether *any* bounded-degree perturbed
   Tseitin is hard for full dag-like Res(⊕) is open.)

Provenance: the pencil proof and exhaustive small-graph corroboration are in the companion
investigation (`investigations/characterize-how-injecting-nonlinear-vertex-cons/`); the Res(⊕)
collapse result is in `investigations/hard-instances-for-up-gauss-resolution-over-parities/`, and the
tree-like `g_edgeless` characterization (with lifting ⊆ perturbation) in
`investigations/decisive-parameter-lower-bound-lifted-tseitin/`.

---

## 5. Computational experiment and results

### 5.1 Framework

This is pure Python with `numpy` and `networkx`. Main pieces:

* **Propagators:** none / UP / failed-literal / UP+GF(2) / semantic oracles (`propagation.py`).
* **Exact searches** (`measures.py`):
  * weak backdoors by breadth-first search over UP-closed states;
  * strong backdoors by an **implicit-hitting-set** loop. Every maximal OPEN state σ forces any
    strong backdoor to hit its unassigned variables, so the minimum hitting set is a lower bound, and
    it is exact when it passes the check;
  * adaptive depth by memoized iterative deepening;
  * minimum tree size by memoized dynamic programming.
* **Semantic measures:** implicants, backbone, independent support, D(f), C(f), s(f).
* **Features:** sizes; widths; occurrence and polarity statistics; primal-graph density, degree,
  clustering, spectral gap, exact or heuristic treewidth, cyclomatic number; circuit depth and
  fan-out; UP probes (root implications, failed literals, mean and max UP gain, propagation rounds,
  fraction of random 25%/50% partial assignments decided); 1-WL hash.
* **Tseitin game solvers:** exact, using 2-core reduction, chain-equivalent moves and the
  cyclomatic lower bound, plus explicit strategy upper bounds.
* **Adversarial sign-swap hill climbing.**

### 5.2 Correctness validation

`python3 -m pytest -q tests` runs 27 tests in under a minute (count corrected 2026-11-30; the
list below covers `test_core.py`; `test_tseitin_game.py` and `test_prior_art.py` check the game
solvers, Theorem 4.4 and Lemma A, and the prior-art computations). They check:

* fast UP equals naive UP;
* every propagator is **sound** and **monotone**, and derived literals are implied;
* the implicit-hitting-set strong backdoor equals brute force (for none/UP/FL);
* the weak-backdoor search equals brute force;
* `wb ≤ dt ≤ sb` and `wb_UP ≤ min implicant`;
* semantic adaptive depth equals the truth-table D(f);
* the implicant search equals a subcube search;
* all parts of Theorem 4.4 on 12 graph types;
* the fast game solver equals the reference solver, and degenerate graphs (single vertex, trees)
  get game value 0;
* the miter CNF equals the game on its constraint graph;
* sign swaps preserve statistics;
* exact treewidth on known graphs.

### 5.3 Competing definitions on canonical formulas (`results/definitions_summary.md`)

Columns:
* `eval_*`: evaluation measures (D, maximum certificate C, minimum certificate, sensitivity);
* `min_impl`: minimum implicant;
* `wb`, `sb`, `dt`: weak backdoor, strong backdoor, adaptive depth, with the propagator as the
  suffix (none / up / fl / gauss);
* `L_up`: minimum number of leaves of a UP decision tree;
* `indep`: minimum independent support.

| example | n | SAT | eval D / C / Cmin / s | min_impl | wb_up | sb_none | dt_none | sb_up | dt_up | L_up | sb_fl | sb_gauss | backbone | indep |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| PHP(4→3) | 12 | no | 0/0/0/0 | – | – | 12 | 7 | 4 | 3 | 6 | 1 | 4 | – | 0 |
| Tseitin K₄ odd | 6 | no | 0/0/0/0 | – | – | 6 | 5 | 3 | 3 | 8 | 2 | **0** | – | 0 |
| Tseitin K₄ even | 6 | yes | 6/6/3/6 | 6 | 3 | 6 | – | 3 | 3 | 8 | 3 | **0** | 0 | 3 |
| Tseitin ladder₄ odd | 12 | no | 0/0/0/0 | – | – | 12 | 7 | 5 | 5 | 32 | 4 | **0** | – | 0 |
| Tseitin ladder₄ even | 12 | yes | 12/12/3/12 | 12 | 5 | 12 | – | 5 | 5 | 32 | 5 | **0** | 0 | 5 |
| parity (direct) n=6 | 6 | yes | 6/6/6/6 | 6 | 5 | 6 | – | 5 | 5 | 32 | 5 | **0** | 0 | 5 |
| complete formula n=5 | 5 | no | 0/0/0/0 | – | – | 5 | 5 | 4 | 4 | 16 | 3 | 0 | – | 0 |
| implication chain n=10 | 10 | no | 0/0/0/0 | – | – | 10 | 4 | **0** | **0** | 1 | 0 | 0 | – | 0 |
| pebbling pyramid h=4 | 10 | no | 0/0/0/0 | – | – | 10 | 5 | **0** | **0** | 1 | 0 | 0 | – | 0 |
| disjoint pairs k=5 | 10 | yes | 10/5/2/5 | 5 | 5 | 10 | – | 5 | 5 | 32 | 5 | 5 | 0 | 10 |
| escape hatch (ladder₃) | 10 | yes | 1/1/1/1 | 1 | **1** | 10 | – | **5** | 5 | 17 | 4 | 5 | 1 | 9 |
| AND-chain(6) = 0 | 11 | yes | 11/11/1/11 | 6 | 1 | 11 | – | 5 | 3 | 6 | 5 | 5 | 1 | 6 |
| random 3-CNF UNSAT | 10 | no | 0/0/0/0 | – | – | 8 | 5 | 2 | 2 | 4 | 1 | 2 | – | 0 |
| random 3-CNF SAT | 10 | yes | 10/10/1/10 | 10 | 2 | 10 | – | 3 | 2 | 4 | 1 | 3 | 10 | 0 |

How to read this table:
* **Evaluation measures are 0 on every UNSAT row.** They measure something else.
* **The same formula gets K ∈ {0, …, n} depending on the propagator.** Tseitin: 3–5 under UP, 0 under
  Gaussian elimination.
* The last row has a **unique model** (backbone = n, minimum implicant = n), yet **2 decisions + UP**
  find it. The information needed to *describe* the solution and the information needed to *reach*
  it are very different.

### 5.4 Census: 668 instances across 30 families (`results/census_summary.md`, `results/census.csv`)

**What was run.**
* Random families: random 3-CNF at densities 3.0 / 4.26 / 5.5 / 8.0; planted 3-CNF; random 2-CNF;
  random Horn; band (chain-like) 3-CNF; tree-structured 2-CNF; XOR systems; renamed ("hidden")
  copies. Each at n = 8, 10, 12, 14, with 8 seeds.
* Tseitin on ladders, 2×k grids, random cubic and random 4-regular graphs, with both charges.
* Parity, complete formulas, pigeonhole, chains, pebbling, disjoint pairs.
* Circuit families: AND-chains, XOR chains and trees, miters, random deep/shallow circuits, formula
  trees.
* Escape hatches, equivalence padding, irrelevant-variable padding.

Every instance records about 29 features and every measure in §2.2 under four propagators. Only 35
of about 7,300 measure computations hit their budget. They are mostly failed-literal variants on
18-edge Tseitin instances, plus `sb_UP` of PHP(5→4). The `extras` suite then computed that value
exactly: **9 of 20 variables**, in 234 s (`results/extras_summary.md`). The PHP row below uses
only the census runs that completed. Including the extras value, it would read K_cert/n =
sb_UP/n = 0.32 (0.17–0.45) and sb_gauss mean 4.67.

| family | inst. | n | SAT frac | K_cert/n mean (range) | sb_UP/n mean (range) | dt_UP/n | dt_none/n (UNSAT) | sb_gauss mean |
|---|---|---|---|---|---|---|---|---|
| band3 | 32 | 8–14 | 0.91 | 0.29 (0.17–0.42) | 0.43 (0.17–0.60) | 0.39 | 0.44 | 4.72 |
| chain | 6 | 6–16 | 0.50 | 0.00 (0.00–0.00) | 0.00 (0.00–0.00) | 0.00 | 0.40 | 0.00 |
| circuit-and-chain-false | 3 | 7–15 | 1.00 | 0.10 (0.07–0.14) | 0.45 (0.43–0.47) | 0.25 | - | 5.00 |
| circuit-and-chain-true | 3 | 7–15 | 1.00 | 0.00 (0.00–0.00) | 0.00 (0.00–0.00) | 0.00 | - | 0.00 |
| circuit-formula-tree | 24 | 9–15 | 1.00 | 0.09 (0.00–0.17) | 0.18 (0.00–0.33) | 0.17 | - | 2.17 |
| circuit-miter-identity | 3 | 8–14 | 0.00 | 0.37 (0.36–0.38) | 0.37 (0.36–0.38) | 0.34 | 0.56 | 0.00 |
| circuit-miter-random | 24 | 8–14 | 0.00 | 0.37 (0.36–0.38) | 0.37 (0.36–0.38) | 0.36 | 0.63 | 0.00 |
| circuit-random-deep | 24 | 8–13 | 0.54 | 0.09 (0.00–0.18) | 0.12 (0.00–0.33) | 0.12 | 0.37 | 1.29 |
| circuit-random-shallow | 24 | 8–15 | 0.96 | 0.09 (0.00–0.14) | 0.17 (0.00–0.33) | 0.16 | 0.33 | 2.00 |
| circuit-xor-balanced | 3 | 7–15 | 1.00 | 0.45 (0.43–0.47) | 0.45 (0.43–0.47) | 0.45 | - | 0.00 |
| circuit-xor-chain | 3 | 7–15 | 1.00 | 0.45 (0.43–0.47) | 0.45 (0.43–0.47) | 0.45 | - | 0.00 |
| complete | 5 | 3–7 | 0.00 | 0.78 (0.67–0.86) | 0.78 (0.67–0.86) | 0.78 | 1.00 | 0.00 |
| equiv-padded | 16 | 10–12 | 0.75 | 0.18 (0.17–0.20) | 0.20 (0.17–0.25) | 0.19 | 0.46 | 2.12 |
| escape-tseitin | 2 | 10–13 | 1.00 | 0.09 (0.08–0.10) | 0.48 (0.46–0.50) | 0.48 | - | 5.50 |
| hidden-random3 | 32 | 8–14 | 0.84 | 0.20 (0.14–0.25) | 0.30 (0.20–0.50) | 0.26 | 0.44 | 3.22 |
| horn | 32 | 8–14 | 0.84 | 0.12 (0.00–0.25) | 0.30 (0.00–0.62) | 0.25 | 0.24 | 3.09 |
| irrelevant-padded | 16 | 5–6 | 0.75 | 0.37 (0.33–0.40) | 0.39 (0.33–0.50) | 0.38 | 0.73 | 2.12 |
| pairs | 3 | 6–14 | 1.00 | 0.50 (0.50–0.50) | 0.50 (0.50–0.50) | 0.50 | - | 5.00 |
| parity | 7 | 3–9 | 1.00 | 0.81 (0.67–0.89) | 0.81 (0.67–0.89) | 0.81 | - | 0.00 |
| pebbling | 3 | 6–15 | 0.00 | 0.00 (0.00–0.00) | 0.00 (0.00–0.00) | 0.00 | 0.52 | 0.00 |
| php | 3 | 6–20 | 0.00 | 0.25 (0.17–0.33)\* | 0.25 (0.17–0.33)\* | 0.24 | 0.62 | 2.50\* |
| planted3 | 32 | 8–14 | 1.00 | 0.19 (0.14–0.25) | 0.35 (0.21–0.58) | 0.29 | - | 3.84 |
| random2 | 32 | 7–14 | 0.97 | 0.15 (0.08–0.25) | 0.29 (0.08–0.50) | 0.27 | 0.15 | 3.09 |
| random3 | 128 | 8–14 | 0.53 | 0.20 (0.14–0.30) | 0.30 (0.14–0.67) | 0.25 | 0.41 | 3.23 |
| tree2 | 32 | 8–14 | 0.66 | 0.10 (0.00–0.25) | 0.12 (0.00–0.38) | 0.12 | 0.19 | 1.12 |
| tseitin-grid | 8 | 7–16 | 0.50 | 0.30 (0.29–0.31) | 0.30 (0.29–0.31) | 0.29 | 0.55 | 0.00 |
| tseitin-ladder | 8 | 9–18 | 0.50 | 0.41 (0.39–0.44) | 0.41 (0.39–0.44) | 0.41 | 0.59 | 0.00 |
| tseitin-regular3 | 64 | 9–18 | 0.50 | 0.41 (0.39–0.44) | 0.41 (0.39–0.44) | 0.40 | 0.60 | 0.00 |
| tseitin-regular4 | 32 | 10–12 | 0.50 | 0.59 (0.58–0.60) | 0.59 (0.58–0.60) | 0.59 | 0.82 | 0.00 |
| xorsat3 | 64 | 6–14 | 0.53 | 0.27 (0.14–0.57) | 0.27 (0.14–0.57) | 0.27 | 0.39 | 0.00 |

Here `n` counts variables that occur in some clause. \* PHP means exclude the budget-exceeded PHP(5→4) `sb_UP` (see above).

**Predictors.** Ridge regression on 22 syntactic/graph features, optionally with 7 UP-probe
features, evaluated with three protocols:
* pooled 5-fold cross-validation;
* leave-one-family-out;
* **within-cell**: random families only. Cells share generator, n and density and differ only in
  seed. In each fold, targets and features are centred with the *training* instances' cell means,
  so no held-out label leaks into the transform. The baseline is "predict the cell's training
  mean", so R² measures what features add beyond family, size and density.

| target | features | pooled CV R² | leave-one-family-out R² | within-cell CV R² | within-cell SD of target |
|---|---|---|---|---|---|
| K_cert/n | syntactic | 0.88 | 0.76 | **0.20** | 0.044 |
| K_cert/n | + UP probes | 0.91 | 0.84 | 0.41 | 0.044 |
| sb_UP/n | syntactic | 0.68 | 0.53 | **0.08** | 0.085 |
| sb_UP/n | + UP probes | 0.84 | 0.71 | 0.45 | 0.085 |
| dt_UP/n | syntactic | 0.75 | 0.65 | **0.12** | 0.070 |
| dt_UP/n | + UP probes | 0.89 | 0.82 | 0.54 | 0.070 |

Reading:
* **Structure predicts which family you are in.** Width, Horn fraction and binary fraction separate
  chains/Horn from parity/Tseitin, and the pooled R² reflects that.
* **Structure barely predicts K inside a family.** At fixed n and density it explains 8–20% of the
  variance out of sample.
* **UP probes help because they sample the target.** The fraction of random partial assignments
  that UP decides is a Monte-Carlo estimate of how close K is to 0. They still leave about half the
  within-cell variance unexplained.
* **Leave-one-family-out exposes extrapolation failures** (syntactic K_cert model):
  * escape-hatch formulas: MAE 0.36 (true 0.09, predicted 0.44);
  * pebbling: 0.16 (true 0);
  * pigeonhole: 0.15;
  * disjoint pairs: 0.15;
  * parity: 0.14;
  * XOR systems: 0.10.
* **Strongest pooled rank correlates of K_cert/n** are a probe (`up_decided_frac_25`, ρ = −0.80),
  then mean width (+0.64), binary-clause fraction (−0.62), Horn fraction (−0.61) and polarity
  imbalance (−0.50). Within random 3-CNF, none exceeds |ρ| = 0.35.

### 5.5 Static vs adaptive UP-decisive information for Tseitin and XOR-miters (`results/tseitin_summary.md`)

The values below come from the graph-level game solvers. They were validated against CNF-level
exhaustive search wherever both run (§5.2). "Exact" is the true optimum. Strategy values are
explicit, valid upper bounds.

**Circular ladders (odd charge).** Static K grows linearly. Adaptive K equals the value of the
binary-search strategy, `2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉`, for **every** k ≥ 3 (Theorem C1, §6; proved
2026-11-30). Exact search agrees wherever it finishes.

| rungs k | edges m | static K = cyclomatic | lower bound 1+⌈log₂c⌉ | adaptive K (exact) | ladder strategy (upper) |
|---|---|---|---|---|---|
| 3 | 9 | 4 | 3 | 4 | 4 |
| 4 | 12 | 5 | 4 | 5 | 5 |
| 5 | 15 | 6 | 4 | 6 | 6 |
| 6 | 18 | 7 | 4 | 6 | 6 |
| 7 | 21 | 8 | 4 | 7 | 7 |
| 8 | 24 | 9 | 5 | 7 | 7 |
| 9 | 27 | 10 | 5 | 8 | 8 |
| 10 | 30 | 11 | 5 | 8 | 8 |
| 11 | 33 | 12 | 5 | 8 | 8 |
| 12 | 36 | 13 | 5 | 8 | 8 |
| 13 | 39 | 14 | 5 | 9 | 9 |
| 14 | 42 | 15 | 5 | 9 | 9 |
| 15 | 45 | 16 | 5 | 9 | 9 |
| 16 | 48 | 17 | 6 | 9 | 9 |
| 32 | 96 | 33 | 7 | 11 (independent solver) | 11 |
| 128 | 384 | 129 | 9 | 15 (Theorem C1) | 15 |
| 512 | 1536 | 513 | 11 | 19 (Theorem C1) | 19 |

*(Rows k = 15, 16 added 2026-11-29 from `results/prior_art/computations.csv`; see §5.10.)*
*(2026-11-30: a second exact solver, written from scratch and sharing no code with `decisive_sat/`
(`independent/ladders/gsolver.py`: kernel multigraphs, `pynauty` canonical forms and edge orbits,
iterative deepening, no ladder-specific pruning), computed every k = 3..34 and every segment
P_L × K₂ with L = 2..36. All values equal the formula (`independent/ladders/circ.log`, `seg.log`).
The solver was validated against literal brute force on 187 graphs and against a third, plain
solver for k ≤ 16 and L ≤ 18. The entries for k = 128 and 512 follow from Theorem C1, not from
search.)*

**Random cubic graphs (odd charge; three graphs per size for exact values, two for strategy bounds).**
Local count statistics and 1-WL colours are identical to the ladders with the same vertex count;
global invariants such as expansion and treewidth differ (§4.6).

| vertices | edges m | static K = cyclomatic | adaptive K exact | bisection strategy (upper) |
|---|---|---|---|---|
| 6 | 9 | 4 | 4, 4, 4 | 5, 5, 5 |
| 10 | 15 | 6 | 6, 6, 6 | 8, 8, 7 |
| 14 | 21 | 8 | 5, 7, 7 | 7, 8, 9 |
| 16 | 24 | 9 | 8, 8, 8 | 10, 10, 10 |
| 18 | 27 | 10 | 8, 8, 8 | 10, 11, 10 |
| 20 | 30 | 11 | 7, 9, 9 | 10, 11, 12 |
| 64 | 96 | 33 | – | 25, 26 |
| 128 | 192 | 65 | – | 44, 46 |
| 256 | 384 | 129 | – | 87, 77 |
| 512 | 768 | 257 | – | 174, 174 |

Compare equal edge counts:
* **m = 30:** ladder (k = 10) needs 8 adaptive decisions; the random cubic graphs need 7, 9 and 9.
* **m ≈ 768:** the ladder strategy uses **17** decisions (k = 256; exact by Theorem C1), while bisection uses 174/174 on
  random cubic graphs. That bisection figure is only an upper bound. The lower bound is the theorem
  in §4.3: linear, via expansion and resolution width.

**XOR-chain miters.** The shifted-ladder order and a random order are signature-matched: identical
statistics, although their 1-WL colours differ for some sizes. Both are UNSAT and compute the
*same* function.

| inputs | edges m | static K | adaptive exact: shifted | adaptive exact: random | strategy upper: shifted | strategy upper: random |
|---|---|---|---|---|---|---|
| 4 | 10 | 4 | 4 | 4 | 5 | 6 |
| 6 | 16 | 6 | 5 | 6 | 7 | 8 |
| 8 | 22 | 8 | 6 | 7 | 8 | 9 |
| 10 | 28 | 10 | 7 | 7 | 9 | 8 |
| 12 | 34 | 12 | **7** | **10** | 11 | 12 |
| 32 | 94 | 32 | – | – | 16 | 26 |
| 128 | 382 | 128 | – | – | 29 | 97 |

A second random order, from the matched-pair suite, gives 7 vs 9 at 12 inputs. 3×k grids give
exact adaptive values 4, 5, 7, 7 for k = 3..6, against static values 4, 6, 8, 10.

### 5.6 Scaling (`results/scaling_summary.md`)

Random 3-CNF, 10 instances per cell; means are over the SAT or UNSAT members of each cell.

| n | density 4.26: #UNSAT/10 | sb_UP (UNSAT) | sb_UP (SAT) | wb_UP (SAT) | density 8: #UNSAT/10 | sb_UP (UNSAT) | dt_UP (UNSAT) |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 2.00 | 2.25 | 2.00 | 10 | 2.00 | 2.00 |
| 10 | 0 | – | 3.00 | 2.00 | 10 | 2.00 | 2.00 |
| 14 | 4 | 2.75 | 3.83 | 2.00 | 10 | 2.00 | 2.00 |
| 18 | 0 | – | 4.10 | 2.30 | 10 | 2.10 | 2.00 |
| 20 | 1 | 4.00 | 5.00 | 2.33 | 10 | 2.20 | 2.00 |
| 22 | 2 | 3.50 | 5.50 | 2.12 | 10 | 2.20 | 2.00 |

Other families (exact):
* **Direct parity:** `wb = sb = dt = n − 1` for n = 3..10.
* **Pigeonhole PHP(p+1→p):** `sb_UP` = 1, 4, 9 and `dt_UP` = 1, 3, 6 for p = 2, 3, 4 (6, 12, 20
  variables). The value 9 is from the `extras` suite.
* **AND-chain asserted false** (4, 6, 8, 10, 12, 16 inputs): `sb_UP` = 3, 5, 7, 9, 11, 15 (= inputs − 1)
  while `dt_UP` = 2, 3, 3, 4, 4, 4 and `wb_UP` = 1. The `extras` suite extends `dt_UP` to 5 for 20, 24
  and 32 inputs (§4.9).

### 5.7 Statistic-preserving hill climbing (`results/matched_summary.md`, `results/matched_climbs.csv`)

Each run starts from a random 3-CNF. It then applies only moves that keep the unsigned incidence
graph, every variable's (positive, negative) counts, and every clause's negation count fixed. It
maximizes or minimizes the exact `sb_UP` (about 250 steps each way). The assertion that the
statistics signature never changes is checked at every step.

| n | density | runs | start sb_UP | min sb_UP reached | max sb_UP reached | runs whose class contains both SAT and UNSAT formulas |
|---|---|---|---|---|---|---|
| 10 | 4.26 | 4 | 5, 3, 3, 4 | **2** | **6** | 0/4 |
| 10 | 6.0 | 4 | 2, 2, 3, 2 | 2 | 4 | 2/4 |
| 12 | 4.26 | 4 | 5, 3, 4, 3 | 2 | 5 | 1/4 |
| 12 | 6.0 | 4 | 2, 2, 2, 3 | 2 | 3 | 0/4 |

Within a single statistics class, the strong UP-backdoor spans a factor of 3 (2 → 6 at n = 10), and
satisfiability itself is not fixed. Because the moves preserve the unsigned incidence graph, these
pairs defeat every predictor built from unsigned structure (local or global) plus polarity and
negation counts. The 1-WL hash of the literal–clause graph does change, so they do not defeat
WL-based predictors. The Tseitin twins of §4.6 defeat both kinds, but only sign-blind WL
(NeuroSAT-style); sign-aware WL separates the twins (correction 2026-11-30).

### 5.8 How large can K be for small UNSAT 3-CNF? (`results/maxk_summary.md`)

Local search maximizing exact `sb_UP`. Moves replace, add or delete a clause. Satisfiable formulas
score −1, so random starts (often SAT) first drift to UNSAT, and afterwards any move that makes the
formula SAT is rejected. Starts are random, or odd Tseitin formulas on cubic graphs:

| n | start | best sb_UP found | best sb_UP / n | clauses |
|---|---|---|---|---|
| 6 | random | 3 | 0.50 | 26 |
| 6 | Tseitin (K₄) | 3 (start value) | 0.50 | 16 |
| 7 / 8 / 9 | random | 3 / 3 / 3 | 0.43 / 0.38 / 0.33 | 29–30 |
| 9 | Tseitin (cubic, 6 vertices) | 4 (start value) | 0.44 | 24 |
| 12 | random | 3 | 0.25 | 66 |
| 12 | Tseitin (cubic, 8 vertices) | 5 (start value) | 0.42 | 32 |

Random-start search never reached what the Tseitin construction achieves. None of the 400–800
sampled moves improved a Tseitin starting point, though that does not establish local optimality
over the full neighbourhood. This is weak, local evidence only. It is consistent with Tseitin being
a good bounded-width construction for static K, but it proves nothing about the true maximum.

### 5.9 Empirical observations (conjecture-generating only) and limitations

Observations:

* **O1. K is small exactly where propagation is strong.** In our data, static UP-K is near 0 only
  for chains, pebbling, Horn-like formulas, true-asserted AND-chains and some random circuits. That
  is nearly a tautology of the definition: it measures UP's reach, not problem difficulty.
* **O2. Depth is irrelevant.** XOR chains (depth n−1) and balanced XOR trees (depth log n) have
  identical K (0.45n). Random deep, narrow circuits and shallow ones have the same `K_cert/n` (0.09).
* **O3. K/n depends on how n is counted.** Equivalence padding doubles n and halves K/n
  (0.18 vs 0.37); unused variables change nothing. Raw n overstates information in exactly the
  cheap, known ways.
* **O4. SAT is easy to certify but not to decide.** At density 4.26, satisfiable instances need
  about 2 decisions + UP to *certify* (`wb ≈ 2`, flat up to n = 22), but have *larger* strong
  backdoors than unsatisfiable instances of the same size (5.5 vs 3.5 at n = 22). Every branch of a
  satisfiable formula must be resolved; an unsatisfiable formula can fail everywhere quickly.
* **O5. Small-n data hide the theorem.** Random 3-CNF at density 8 shows `sb_UP ≈ 2` all the way to
  n = 22, although theory guarantees Θ(n) growth eventually (§4.3).
* **O6. The propagator is decisive.** `sb_gauss = 0` for every Tseitin, parity, XOR-system and miter
  instance, against 0.27n–0.81n under UP.
* **O7. Evaluation measures do not track decision measures.** Escape hatch: D(f) = 1 but sb = 5.
  Random SAT with a unique model: D(f) = 10 but wb = 2. UNSAT: D = 0 always.

Limitations:
* exhaustive methods cap n at 22, and pure-Python search keeps most instances at n ≤ 20;
* all asymptotic claims rest on theorems, not on these data;
* only UP, failed literals and Gaussian elimination are modelled; clause learning, restarts and
  component caching are not (see Dilkina et al. and Zulkoski et al. for learning-sensitive
  backdoors);
* the feature set (29) is smaller than SATzilla's (48–91);
* hill climbing and max-K search are local and give lower bounds on ranges, not exact extremes;
* instance families are my choice, and a different benchmark mix would change the pooled
  statistics, though not the matched-pair counterexamples.

Reproduction:

```bash
python3 -m pytest -q tests
python3 -m decisive_sat.experiments all --workers 14   # includes the extras suite
```

Seeds are fixed, so re-running reproduces every number.

### 5.10 Prior-art computations (`results/prior_art/`; added 2026-11-29)

Purpose: compare `g_forest` and `g_edgeless` with candidate known parameters (§8.1), and test the
conjectures of §6 and §9 on exhaustive graph classes. Code: `prior_art.py` (parameters, cubic
generator), `prior_art_run.py` (table driver), `prior_art_summary.py` (hypothesis checks); tests in
`tests/test_prior_art.py`. Data: `computations.csv` (5755 rows, graph6 in the last column), full
check output in `summary_raw.txt`, write-up in `computations_summary.md`. Every value is exact. A
search that exceeds its node budget or wall-clock limit (900 s for `g_forest`, 240 s otherwise) is
left blank, never estimated.

**Coverage.**
* All connected graphs on 1–7 vertices (`networkx` atlas, 996 graphs; exhaustive).
* All **4681** connected cubic graphs on 4–16 vertices (1, 2, 5, 19, 85, 509, 4060), isomorph-free.
  `nauty` was not available, so they come from our own generator
  (`prior_art.connected_cubic_graphs`). Its counts equal OEIS A002851 for every n ≤ 16
  (`cubic_generation.log`). An earlier version missed one 16-vertex graph; the log records how this
  was found and fixed.
* 40 random cubic graphs, 10 each on 14, 16, 18 and 20 vertices (seed 2026; sampled, not exhaustive).
* Named families: circular ladders k = 3..16, Möbius ladders k = 3..10, 11 grids (2×3 to 5×5),
  Petersen, Heawood, Q₃, K₃,₃, dodecahedron.

**Identities that hold (0 counterexamples).**
* `g_edgeless = χ'_r(G)` (edge-ranking number): 1119 graphs (`g_edgeless` was run only for m ≤ 18).
* `g_forest = ed_F` (the literal recursion "0 on a forest, else 1 + min_e max over components",
  solved without the 2-core and chain reductions of `forest_game_value`): 5753 graphs.
* *Caveat:* in both items the two sides are the same recursion. These are consistency checks between
  independent solvers, not new information. The content is the identification with edge ranking
  (§8.1).
* CNF cross-check (`crosscheck_cnf.csv`) on 10 graphs (K₄, K₃,₃, prism₃, ladder₄, K₅, 3×3 grid,
  bowtie, Petersen, wheel W₆, triangle with 4 pendant edges): brute-force `dt_UP` of the odd Tseitin
  CNF equals `g_forest`, and `dt_none` equals `g_edgeless = χ'_r`.
* **C1** for k = 3..16: `g_forest(ladder_k) = min(k+1, 2+s(k))` = 4, 5, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9,
  9, 9. *(2026-11-30: C1 is now proved for all k (Theorem C1, §6). An independent solver extends the
  exact values to k = 34 and to segments with L ≤ 36 (§5.5, `independent/ladders/`).)*
* `1 + ⌈log₂ c⌉ ≤ g_forest ≤ c` for c ≥ 1: 5753 graphs.

**Identities that fail (smallest counterexample first).**
* *Elimination distance of L(G) to line graphs of forests* (claw-free block graphs). Always
  `ed ≤ g_forest ≤ ed + 1`. The two differ, by exactly 1, on 36 of 1681 graphs, and every one of
  them contains a triangle. Smallest: **C₃** (g = 1, ed = 0); next G130 (v = 6, m = 7). The cause is
  Whitney's exception L(K₃) = L(K₁,₃).
* *Cycle-matroid deletion depth* (`dd(M(G)) − 1`; the robber may retreat into a single block). Always
  `≤ g_forest` (1667 graphs), with inequality on 1439 of them. Smallest gap: the **bowtie**, 2 vs 1.
* *Any function of the edge rank of the 2-core.* None exists: **C₅** has `χ'_r = 4`, `g_forest = 1`,
  and the **diamond K₄−e** has `χ'_r = 4`, `g_forest = 2`. Only `g_forest ≤ χ'_r(2-core)` holds
  (1675 graphs, 0 violations).
* *`g_edgeless − g_forest ≤ ⌈log₂ v⌉ + O(1)`* (§9 step 2) fails without a degree bound. Stars
  `K_{1,d}` have `g_forest = 0` and `χ'_r = d`, so the excess over `⌈log₂ v⌉` is
  `d − ⌈log₂(d+1)⌉ → ∞` (largest in the data: 3, at K₁,₆). The largest excess by maximum degree Δ is
  0, 1, 1, 2, 3 for Δ ≤ 2, 3, 4, 5, 6. For all 621 cubic graphs on ≤ 14 vertices (edge rank was not
  computed at 16) the excess is ≤ 0, and `χ'_r − g_forest ∈ {2, 3}`.

**Treewidth and pathwidth** (exact).
* For every graph with c ≥ 2: `g_forest ≥ tw` (5752 checks) and `g_forest ≥ pw` (5753 checks), 0
  violations. For c ≤ 1, `tw ≤ g_forest` fails on 78 graphs (smallest K₂: 0 < 1; C₃: 1 < 2), but
  `g_forest ≥ tw − 1` holds everywhere. Both treewidth facts are now proved (S5, §6). The pathwidth
  bound is not proved.
* Ratios over graphs with c ≥ 2:

| family | graphs | g_forest/tw (min – max) | g_forest/(tw·log₂ v) (min – max) |
|---|---|---|---|
| all | 5673 | 1.000 (K₄) – 3.000 (G1184) | 0.347 (dodecahedron) – 1.069 (G1245) |
| cubic, exhaustive ≤ 16 | 4681 | 1.000 (K₄) – 2.667 (cubic16_284) | 0.368 (cubic14_278) – 0.667 (cubic16_284) |
| random cubic 14–20 | 40 | 1.500 – 2.333 | 0.384 – 0.583 |
| circular ladders | 13 | 1.333 – 2.250 | 0.418 – 0.556 |
| atlas (≤ 7 vertices) | 916 | 1.000 – 3.000 | 0.356 – 1.069 |

* **Dense graphs gain nothing from adaptivity.** `g_forest = c` for K₃, K₄, K₅, K₆ (1, 3, 6, 10),
  for G1245 (v = 7, m = 18, c = 12) and for K₇−e (G1251, c = 14); K₇ exceeded the budget. If
  `g_forest(K_n) = c(K_n)` continues (verified for n ≤ 6), then `g_forest/(tw·log₂ v)` grows like
  n/log n on K_n. So any `O(tw·log v)` upper bound needs bounded degree.
* **Bisection width is the best single predictor on cubic graphs.** Spearman ρ with `g_forest`,
  exhaustive cubic graphs at fixed n:

| n | bisection width | edge expansion | pw | tw | treedepth | girth |
|---|---|---|---|---|---|---|
| 12 | 0.979 | 0.817 | 0.70 | 0.52 | 0.58 | 0.38 |
| 14 | 0.966 | 0.872 | 0.67 | 0.70 | 0.56 | 0.30 |
| 16 | 0.939 | 0.856 | 0.79 | 0.69 | 0.68 | 0.33 |

  At n = 12, bisection width 2, 4, 6 gives `g_forest` = 5, 6, 7 for all but one graph. Treewidth
  alone does not separate the values (tw = 3 occurs with `g_forest` = 5, 6 and 7).

**Missing (budget exceeded or not run).**
* `g_forest` and `ed_F`: K₇ and the 5×5 grid. `tw`: ladder₁₆. Treedepth: ladders 13–16, 5×5 grid.
  Vertex elimination distance to a forest: ladders 13–16, 4×6 and 5×5 grids.
* Bisection width and edge expansion: not run for v > 22.
* On the 4060 cubic graphs with 16 vertices, edge rank, 2-core edge rank, `ed` of L(G) and matroid
  deletion depth were not computed ("light mode"). `g_edgeless` exists only for m ≤ 18. A further
  14–28 rows per column miss these four values on large or dense graphs.
* Total cost: about 25.7 CPU-hours, plus 3701 s to generate the cubic graphs.

Reproduction (reads the shipped `results/prior_art/cubic_{n}.g6` files):

```bash
python3 -m pytest -q tests/test_prior_art.py
python3 -m decisive_sat.prior_art_run table --workers 14     # writes computations.csv
python3 -m decisive_sat.prior_art_run crosscheck             # writes crosscheck_cnf.csv
python3 -m decisive_sat.prior_art_summary                    # prints the checks in summary_raw.txt
```

---

## 6. Strongest surviving conjectures and statements

Proved or cited, and true:

* **S1 (circuits).** `sb_UP ≤ #inputs`, so the "effective information" of a Tseitin-encoded circuit
  instance is at most its input count, not its variable count. This is known in spirit; exploiting
  it naively is exponentially bad (Järvisalo–Junttila).
* **S2 (UNSAT sandwich).** `w(F⊢⊥) − w(F) ≤ dt_UP(F) ≤ dt_none(F) ≤ (tw(F)+1)⌈log₂ n⌉ + O(1)`.
  Adaptive decisive depth is *bounded above* by structure. It is bounded *below* only by a global
  expansion-type quantity (width) that no local statistic sees. For Tseitin formulas, both ends are
  graph parameters within a log factor of each other (Galesi–Talebanfard–Torán; Alekhnovich–Razborov
  Thm 2.12).
* **S3 (Tseitin exactness).** Theorem 4.4 (full proof in §4.4, 2026-11-30).
* **S4 (ladders).** `1 + ⌈log₂(k+1)⌉ ≤ g_forest(circular ladder with k rungs) ≤ min(k+1, 2 + s(k))`,
  where `s(1) = 0` and `s(L) = min(L − 1, 2 + s(⌈L/2⌉))`.
  * The lower bound is Theorem 4.4(5).
  * The upper bound is an explicit strategy: break the ring with 2 edge queries, then repeatedly cut
    the robber's segment in the middle with 2 queries, or delete its L − 1 cycle-closing edges.

  So adaptive K is Θ(log k) while static K is k + 1.
  *(2026-11-30: superseded by Theorem C1 below. The upper bound is exact, and the lower bound
  `1 + ⌈log₂(k+1)⌉`, about log₂ k, is only about half of the true value 2 log₂ k + O(1).)*
* **S5 (treewidth lower bound; added 2026-11-29).** Here `tw(G)` is the treewidth of the *graph* G,
  not the primal treewidth of its Tseitin formula. For every graph G:
  * (a) `tw(G) ≤ g_forest(G) + 1`;
  * (b) `tw(G) ≤ g_forest(G)` whenever `g_forest(G) ≥ 2`. For connected G this holds exactly when
    c ≥ 2, since `g_forest = 0` iff c = 0, `g_forest = 1` if c = 1, and `g_forest ≥ 1 + ⌈log₂ c⌉ ≥ 2`
    if c ≥ 2 (Theorem 4.4(5)).

  K₄ (tw = 3 = `g_forest`) shows (b) is tight. Trees (0 < 1) and cycles (1 < 2) show (a) is tight and
  that (b) needs its hypothesis. The data agree: 0 violations of (b) in 5752 checks (§5.10).

  *Proof.* Write `g = g_forest` and use the recursive form of the game of §4.4. It follows directly
  from the game, because deletions are permanent and moves count only along the robber's branch, and
  it is checked against the solver on 5753 graphs (§5.10). `g(H)` is the maximum over the components C
  of H; `g(C) = 0` if C is a tree; otherwise `g(C) = 1 + min_{e ∈ E(C)} g(C − e)`.
  * *Edge lemma.* `tw(H + e) ≤ tw(H) + 1`: add one endpoint of e to every bag.
  * *Subgraph monotonicity.* `g(H) ≤ g(G)` for H ⊆ G. Proof by induction on |E(G)|. It suffices
    to take a component H' of H inside a component C of G. If H' is a tree, there is nothing to prove.
    Otherwise C is not a tree; take e with `g(C − e) = g(C) − 1`. If e ∈ H', then
    `g(H') ≤ 1 + g(H' − e) ≤ 1 + g(C − e) = g(C)`. If e ∉ H', then
    `H' ⊆ C − e` and `g(H') ≤ g(C − e) < g(C)`. Both use the induction hypothesis on C − e.
  * *(a)* by induction on `g`. If `g(G) = 0`, G is a forest and tw ≤ 1. Otherwise, for each component
    C that is not a tree, choose e with `g(C − e) = g(C) − 1 ≤ g(G) − 1`. By induction,
    `tw(C − e) ≤ g(G)`, so by the edge lemma `tw(C) ≤ g(G) + 1`. Tree components have tw ≤ 1.
  * *(b)* We show `tw(G) ≤ max(g(G), 2)` by induction on `g`.
    * *Case g(G) ≤ 2.* Suppose tw(G) ≥ 3. Then G has a K₄ minor (graphs without one have tw ≤ 2).
      Because K₄ has maximum degree 3, G then contains a subdivision S of K₄ as a subgraph. S is
      connected with c(S) = 3, so `g(S) ≥ 1 + ⌈log₂ 3⌉ = 3` (Theorem 4.4(5)). By monotonicity,
      `g(G) ≥ 3`, a contradiction.
    * *Case g(G) = k ≥ 3.* A component C with `g(C) ≤ 2` has tw(C) ≤ 2 by the first case. Otherwise
      choose e with `g(C − e) = g(C) − 1 ≤ k − 1`. By induction, `tw(C − e) ≤ max(k − 1, 2) = k − 1`,
      so `tw(C) ≤ k`. ∎

  Consequences:
  * The lower half of the §8 target `Ω(tw) ≤ g_forest` is now proved, with constant 1 and no degree
    bound.
  * In C3, the direction "`g_forest/c → 0` ⇒ `tw = o(c)`" is proved.
  * Nothing here bounds `g_forest` from above by treewidth. The friendship graph F_n (below) has
    tw = 2 and `g_forest = n`.
  * `pw ≤ g_forest` (c ≥ 2) also holds in all data, but is not proved.

* **Theorem C1 (ladder formula; conjectured in the first version of this report, proved
  2026-11-30).** Let `Λ_k = C_k × K₂` be the circular ladder with k ≥ 3 rungs, and write P_L for the
  ladder segment `P_L × K₂` with L rungs. With s as in S4,

      g_forest(Λ_k) = 2 + s(k) = 2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉     (k ≥ 3),
      g_forest(P_L) =     s(L) =     ⌈log₂ L⌉ + ⌈log₂(L/3)⌉     (L ≥ 2).

  For k = 3..16 this gives 4, 5, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9. In general
  `2 log₂ k + 2 − log₂ 3 ≤ g_forest(Λ_k) < 2 log₂ k + 4 − log₂ 3`.
  * *Simplification.* The `min(k+1, ·)` branch of S4 is never strictly needed. By definition
    s(L) ≤ L − 1, so 2 + s(k) ≤ k + 1, with equality exactly for k ≤ 5. Inside s, the halving
    branch is strictly smaller than L − 1 from L = 6 on (it ties at L = 4, 5).
  * *S4's lower bound is superseded:* `1 + ⌈log₂(k+1)⌉` is about half of the true value.
  * *Status (honest caveats).* The proof below is a hand proof, written 2026-11-30 during an
    independent audit of this report. It has **not yet had an external reader**. The least formal
    step in the first draft was the Ring case of the structure lemma ("no dangling rim path"); it is
    written out in full below (Step 3). The following ingredients were also machine-checked. These
    checks are evidence, not part of the proof; the code is in `independent/ladders/` and shares no
    code with `decisive_sat/`.
    * The arithmetic facts (A3)–(A5) with exact integers: (A3) and (A4) for M ≤ 1500, (A5) for
      L < 30000 (`arith_check.py`; 0 failures).
    * The structure lemma (with assertions on the formula for c(B) in each type) and the transition
      lemma, for every component and every edge: exhaustively on all 2^{3k} subgraphs of Λ_k for
      k = 3, 4, 5, 6 (299,520 subgraphs), and on 27,000 random subgraphs for k = 7, 8, 10, 12, 16, 20
      (`potential_check.py`; 0 failures, 0 assertion errors).
    * The bound `g ≥ ⌈log₂ F⌉` of Step 5 against exact g on 3,017 random components of subgraphs of
      Λ_k, k ∈ {4, 6, 8, 10, 12}: 0 violations, equality in 2,940 (`pc_gb.log`).
    * The theorem itself against exact search that uses no ladder-specific bound: k = 3..34 and
      L = 2..36 (`gsolver.py`), k ≤ 16 and L ≤ 18 (`solver_plain.py`), and k ≤ 16 with this repo's
      `tseitin_game.forest_game_value` (§5.10). The optimal first moves found by the solver are
      exactly the strategy of Step 1: cut a rim edge, then the parallel or the opposite rim edge
      at the midpoint. Just below a jump of s (e.g. k = 6, 8, 12) these are the only optimal moves
      (`moves.log`).

  *Proof.* Write `g = g_forest` and use the recursive form of the game (§4.4, S5). Facts used:
  g(H) is the maximum over the components of H; g(C) = 0 iff C is a tree, so g(C) ≥ 1 if C has a
  cycle; `g(C) ≤ 1 + g(C − e)` for every edge e of a connected C with a cycle; `g ≤ c`
  (Theorem 4.4(5)); and subgraph monotonicity (S5). c(·) is the cyclomatic number.

  **Notation.** In Λ_k the columns are i ∈ Z_k. Column i has the vertices u_i, v_i and the *rung*
  `r_i = u_i v_i`. *Gap* i (between columns i and i+1) holds the two *rim edges*
  `t_i = u_i u_{i+1}` and `b_i = v_i v_{i+1}`. For k ≥ 3, Λ_k is simple. `P_L = Λ_L − t_{L−1} −
  b_{L−1}` (columns 0..L−1 in a row; P_1 is one rung and P_2 is a 4-cycle). For 2 ≤ L ≤ k, P_L is a
  subgraph of Λ_k (columns 0..L−1).

  **Step 1 (upper bound).** `g(P_L) ≤ s(L)` for L ≥ 1 and `g(Λ_k) ≤ 2 + s(k)`.
  * g(P_1) = 0 = s(1), and `g(P_L) ≤ c(P_L) = L − 1`.
  * For L ≥ 2, let h = ⌈L/2⌉. `P_L − t_{h−1}` is connected, and deleting `b_{h−1}` as well leaves
    the disjoint segments on columns 0..h−1 and h..L−1, i.e. P_h and P_{L−h}. So
    `g(P_L) ≤ 1 + g(P_L − t_{h−1}) ≤ 2 + max(g(P_h), g(P_{L−h})) = 2 + g(P_h)`. The last step is
    monotonicity, since L − h ≤ h. (If `P_L − t_{h−1}` is a tree, the middle term is 0 and the bound
    holds trivially.) By induction on L, `g(P_L) ≤ min(L − 1, 2 + s(h)) = s(L)`.
  * `Λ_k − t_{k−1}` is connected and has a cycle, and `Λ_k − t_{k−1} − b_{k−1} = P_k`. So
    `g(Λ_k) ≤ 2 + g(P_k) ≤ 2 + s(k)`.

  **Step 2 (the weight function f).** Define f on reals x ≥ 1 by `f(x) = 2(x − 1)` on [1, 3] and
  `f(x) = 2^{j+2}(x − 2^{j+1})` on [3·2^j, 3·2^{j+1}] for j ≥ 0.
  * (A1) f is continuous (at x = 3·2^{j+1} both pieces give 4^{j+2}), increasing, piecewise linear
    and **convex**: its slopes are 2, 4, 8, … . Integer values: f(1..8) = 0, 2, 4, 8, 12, 16, 24, 32.
  * (A2) `f(x) = 4 f(x/2)` for x ≥ 3. On [3, 6], f(x) = 4x − 8 and f(x/2) = x − 2. For x in
    [3·2^j, 3·2^{j+1}] with j ≥ 1, x/2 lies in [3·2^{j−1}, 3·2^j] and `f(x/2) = 2^j(x − 2^{j+1})`.
  * (A3, rung) `2 f(M − 1) ≥ f(M)` for integers M ≥ 3. For M = 3, 4, 5 directly: 2·2 ≥ 4, 2·4 ≥ 8,
    2·8 ≥ 12. For M ≥ 6, let M ∈ [3·2^j, 3·2^{j+1}] with j ≥ 1. By convexity,
    `f(M) − f(M − 1) ≤ 2^{j+2}`. Since M − 1 ≥ 3·2^j − 1 and the slope below 3·2^j is 2^{j+1},
    `f(M − 1) ≥ 4^{j+1} − 2^{j+1} ≥ 2^{j+2}` (j ≥ 1). So `f(M) ≤ 2 f(M − 1)`.
  * (A4, split) `2(f(x) + f(M − x)) ≥ f(M)` for integers M ≥ 3 and 1 ≤ x ≤ M − 1. By convexity,
    `f(x) + f(M − x) ≥ 2 f(M/2)` (M/2 ≥ 1.5 lies in the domain), and `4 f(M/2) = f(M)` by (A2).
  * (A5, closed form) `⌈log₂ f(L)⌉ = s(L) = ⌈log₂ L⌉ + ⌈log₂(L/3)⌉` for integers L ≥ 2.
    * Let a(2m+1) = 2^{m+1} and a(2m) = 3·2^{m−1}, so a(1), a(2), … = 2, 3, 4, 6, 8, 12, … and
      a(t+2) = 2a(t). Then f(a(t)) = 2^t, and f is strictly increasing, so
      `⌈log₂ f(L)⌉ = min{t : L ≤ a(t)} =: t(L)`.
    * t(L) = L − 1 = s(L) for L = 2, 3 (and also for L = 4, 5).
    * For L ≥ 4 let h = ⌈L/2⌉ ≥ 2 and assume s(h) = t(h). Then `2 + s(h) ≤ 2 + (h − 1) ≤ L − 1`,
      so `s(L) = 2 + s(h)`. Also `h ≤ a(t) ⇔ L ≤ 2a(t) = a(t + 2)` (a(t) is an integer for t ≥ 1),
      and t(L) ≥ 3 because L > a(2) = 3. Hence `t(L) = 2 + t(h) = s(L)`.
    * For L ∈ (3·2^j, 2^{j+2}] both sides equal 2j + 3, and for L ∈ (2^{j+2}, 3·2^{j+1}] both sides
      equal 2j + 4 (j ≥ 0). L = 2, 3 give 1 and 2.

  **Step 3 (structure lemma).** Let H ⊆ Λ_k (k ≥ 3). A *cyclic block* of H is a connected
  component B of H minus its bridges with c(B) ≥ 1. Every cycle of H lies in exactly one cyclic
  block, and the cyclic blocks are 2-edge-connected. Two consequences are used below: (i) every
  vertex of B has degree ≥ 2 in B (the only edge at a vertex of degree 1 is a bridge); (ii) every
  non-empty edge cut of B has at least 2 edges. Let n_i ∈ {0, 1, 2} be the number of rim edges of B
  in gap i. Then B is of exactly one of three types:
  * **(Open)** Some n_j = 0.
    * Cutting Λ_k at gap j leaves a segment with columns j+1, …, j+k in a row, and B lies in it.
      Since B is connected and edges join only equal or adjacent columns, the columns of B form an
      interval [a, b] of this row. a < b, since one column holds at most one edge and B has a cycle.
    * For a ≤ i < b, the rim edges in gap i form an edge cut of B: they separate the columns up
      to i from the columns after i. By (ii), n_i = 2.
    * u_a has only the B-edges t_a and possibly r_a, so r_a ∈ B by (i). In the same way r_b ∈ B.
    * So B is the segment on columns a..b with both rims and M ≥ 2 rungs, including r_a and r_b:
      a subdivided P_M with c(B) = M − 1. **Weight** `w(B) = f(M)`.
  * **(Full)** All n_i = 2. Then B contains both rim cycles and R rungs, and
    c(B) = (2k + R) − 2k + 1 = R + 1. R ≥ 1 because B is connected, and R ≠ 1 because a single rung
    would be a bridge. So R ≥ 2. **Weight** `w(B) = 4 f(R)`.
  * **(Ring)** All n_i ≥ 1, and `Z = {i : n_i = 1}` is not empty.
    * The gaps in Z cut the cyclic sequence of columns into |Z| *arcs*: maximal runs of consecutive
      columns with no Z-gap inside. (If |Z| = 1, the single arc has all k columns, and its two ends
      are separated by the Z-gap.) Every gap inside an arc has n_i = 2. Each column carries a vertex
      of B, because each gap carries an edge of B. Let M_s be the number of rungs of B in arc s.
    * *An arc with ≥ 2 columns is a block of full ladder.* Let a be its first column. The Z-gap
      a − 1 holds exactly one of t_{a−1}, b_{a−1}; say t_{a−1}. Then v_a is in B (b_a is in B,
      because gap a is inside the arc), and its only possible B-edges are b_a and r_a. By (i),
      r_a ∈ B. In the same way the last column of the arc carries a rung. So the arc is a subdivided
      P_{M_s} with full rims and both end rungs, and M_s ≥ 2. We call it a *block*.
    * *An arc with 1 column i is part of a path.* B has exactly one edge in gap i − 1 and one in
      gap i, with endpoints x, y ∈ {u_i, v_i}. If r_i ∉ B, then x and y have no other B-edges, so
      x = y by (i) (M_s = 0). If r_i ∈ B, then both ends of r_i need a second B-edge, so x ≠ y and
      the path enters on one rim, crosses r_i and leaves on the other (M_s = 1).
    * So there is *no dangling rim path*: B is a cyclic chain of blocks, joined by paths that
      consist of the Z-gap edges and the single-column arcs. Call the edges of these paths
      (Z-gap edges, and rungs of arcs with M_s = 1) *connectors*. Each block is
      2-edge-connected, and deleting any one connector leaves the blocks joined in a row by bridges.
      Hence `c(B) = 1 + Σ_{M_s ≥ 2} (M_s − 1)`.
    * **Weight** `w(B) = 2 Σ_{M_s ≥ 2} f(M_s)` if there is at least one block, and `w(B) = 2` if
      there is none (then B is a single cycle).

  For H ⊆ Λ_k define `F(H) = Σ w(B)` over the cyclic blocks B of H (F = 0 for a forest). Then:
  * `F(P_L) = f(L)` (one Open block with M = L), and `F(Λ_k) = 4 f(k)` (one Full block with R = k).
  * Every weight lies in {2} ∪ [4, ∞), and w(B) = 2 iff B is a single cycle. Indeed, an Open B has
    w = f(M) = 2 iff M = 2 (a subdivided 4-cycle) and w ≥ f(3) = 4 otherwise; a Full B has
    w ≥ 4 f(2) = 8; a Ring has w = 2 iff it has no block (then c(B) = 1) and w ≥ 2 f(2) = 4
    otherwise.
  * So for connected H with a cycle, F(H) ≥ 2, and F(H) < 4 iff H has exactly one cyclic block
    and it is a single cycle.

  **Step 4 (transition lemma).** If H ⊆ Λ_k is connected, F(H) ≥ 4 and e ∈ E(H), then some
  component H' of H − e has `F(H') ≥ F(H)/2`.
  * *e is a bridge of H.* Each cyclic block of H lies on one side of e and is unchanged. So the two
    components of H − e have weights that add up to F(H), and the larger one has at least F(H)/2.
  * *e lies in the cyclic block B.* Then H − e is connected. Its cyclic blocks are the other cyclic
    blocks of H, unchanged, plus the cyclic blocks of B − e, because every cycle lies in one
    cyclic block. If B is a single cycle, F drops by 2, and `F − 2 ≥ F/2` because F ≥ 4. Otherwise
    it suffices to show that the cyclic blocks of B − e have total weight ≥ w(B)/2. Each new cyclic
    block is classified by its own counts n_i. Deleting e can leave dangling rim paths; these are
    bridges of B − e and are not part of any new cyclic block.
    * **Open, M ≥ 3.**
      * e = a rung. B − e has one cyclic block, Open with M − 1 rungs. (If e was an end rung, the
        end columns up to the next rung become dangling.) Weight `f(M − 1) ≥ f(M)/2` by (A3).
      * e = a rim edge in gap i, a ≤ i < b. The other rim edge in gap i becomes a bridge. The left
        part has x ≥ 1 rungs (r_a) and the right part has M − x ≥ 1 rungs (r_b). Each part is Open
        with its number of rungs if that is ≥ 2, and acyclic otherwise. Weight
        `f(x) + f(M − x) ≥ f(M)/2` by (A4), with f(1) = 0.
    * **Full, R ≥ 2.**
      * e = a rim edge, say t_i. The stretches of top rim between gap i and the nearest rung on
        each side (if any) become dangling. What remains is a Ring with one block of R rungs (the long
        way round, from the first rung after gap i to the last rung before it), closed by the bottom
        rim through gap i. Weight `2 f(R) = w(B)/2`.
      * e = a rung, R ≥ 3. B − e is Full with R − 1 rungs. Weight `4 f(R − 1) ≥ 2 f(R) = w(B)/2` by
        (A3).
      * e = a rung, R = 2. The other rung becomes a bridge between the two rim cycles, which are
        single cycles. Weight 2 + 2 = 4 = 4 f(2)/2 = w(B)/2.
    * **Ring with at least one block** (every edge of B is a connector, a rung of a block, or a rim
      edge inside a block).
      * e = a connector. The ring opens: B − e is a row of the blocks joined by bridges, and each
        block is now Open with M_s rungs. Weight `Σ f(M_s) = w(B)/2`.
      * e = a rung of a block with M_s ≥ 3. That block becomes a block with M_s − 1 rungs (if e was
        an end rung, the end column joins the connecting path and a rim stub becomes dangling). The
        rest is unchanged. Loss `2 f(M_s) − 2 f(M_s − 1) ≤ f(M_s) ≤ w(B)/2`, by (A3) and
        w(B) ≥ 2 f(M_s).
      * e = a rim edge inside a block with M_s ≥ 3. Its gap becomes a Z-gap, and the block splits
        into parts with x and M_s − x rungs (a part with 1 rung becomes part of a connecting path).
        B − e is still a Ring. Loss `2 f(M_s) − 2(f(x) + f(M_s − x)) ≤ f(M_s) ≤ w(B)/2` by (A4).
      * e = a rung or rim edge of a block with M_s = 2. The block becomes part of a connecting path,
        and the loss is 2 f(2) = 4. If B has ≥ 2 blocks, w(B) ≥ 8 and the loss is ≤ w(B)/2. If it
        is the only block, w(B) = 4 and B − e is a single cycle with weight 2 = w(B)/2.

    In every case the claim holds. ∎ (Step 4)

  **Step 5 (potential lower bound).** For every connected H ⊆ Λ_k with a cycle,
  `g(H) ≥ ⌈log₂ F(H)⌉`. Induction on |E(H)|.
  * If F(H) < 4, then F(H) = 2 (Step 3), and g(H) ≥ 1 = log₂ 2.
  * Otherwise let e* be an optimal first move, so `g(H) = 1 + g(H − e*) ≥ 1 + g(H')` for the
    component H' of Step 4. `F(H') ≥ F(H)/2 ≥ 2`, so H' has a cycle, and by induction
    `g(H') ≥ log₂ F(H') ≥ log₂ F(H) − 1`. So g(H) ≥ log₂ F(H), and g(H) is an integer.

  **Step 6 (conclusion).**
  * `g(Λ_k) ≥ ⌈log₂ 4 f(k)⌉ = 2 + ⌈log₂ f(k)⌉ = 2 + s(k)`, by Step 5 and (A5).
  * For L ≥ 2, apply Step 5 to P_L ⊆ Λ_{max(L,3)}: `g(P_L) ≥ ⌈log₂ f(L)⌉ = s(L)`.
  * With Step 1, both are equalities, and (A5) gives the closed forms. ∎

Conjectures supported by exact data (not proved):

* **C1 (ladder formula)**: *proved 2026-11-30; now Theorem C1 above.* It was stated as
  `g_forest(ladder_k) = min(k+1, 2 + s(k))`; the `min` is never strictly needed.
* **C2 (miters).** For XOR-chain miters with a random input order, the adaptive UP depth grows
  linearly in the number of inputs. With the ladder-like order it grows as Θ(log). This would follow
  from expansion of random matchings plus F3. The strategy upper bounds in §5.5 are consistent with it.
* **C3 (SAT/UNSAT twin gap).** By Theorem 4.4, the satisfiable twin needs `c` adaptive decisions and
  the unsatisfiable twin needs `g_forest(G)`. Conjecture: **for graphs of bounded maximum degree**,
  `g_forest(G)/c(G) → 0` iff `tw(G) = o(c(G))`, up to log factors. In other words, the satisfiable
  twin is asymptotically harder exactly when the graph is far from an expander.
  * *The degree bound is necessary (2026-11-29).* The friendship graph F_n (n triangles sharing one
    vertex) has tw = 2 but `g_forest = c = n`: every deletion breaks at most one triangle and leaves
    the graph connected (brute force for n ≤ 4, `results/prior_art/literature_report.md` §3). Dense
    graphs behave the same way: `g_forest = c` for K₃–K₆ and K₇−e (§5.10).
  * The "⇒" direction is now proved by S5 (`tw ≤ g_forest + 1`). The open part is "⇐", i.e. an upper
    bound `g_forest = O(tw·log v)` for bounded degree.
  * Evidence: ladders (tw = O(1), ratio → 0); random cubic graphs (exact ratios 0.64–0.82 at 20
    vertices; strategy bound ≤ 0.68 at 512 vertices, with the ratio bounded away from 0 by F3).
* **C4 (refined H\*).**
  * Proven part: when primal treewidth is bounded, refutation-side adaptive K is O(log n) (S2),
    while certificate-side K can still be linear (disjoint pairs have treewidth 1 and wb = n/2).
  * Conjectural part: the "small decisive information" reported for industrial instances is mostly a
    refutation-side, low-width phenomenon plus encoding redundancy (S1, O3), not a property of
    satisfiability in general.

---

## 7. Relationship to P vs NP

> **Update (2026-10-27): claimed refutations of ETH.** On 2026-10-27, OpenAI and Anthropic each
> released a paper with a Lean 4 formalization that claims to refute ETH, and hence SETH:
>
> * OpenAI, *The Exponential Time Hypothesis is False* (dated 17 Oct 2026, revised 25 Oct 2026).
>   It gives a deterministic, polynomial-space algorithm that counts the satisfying assignments of a
>   k-CNF (k fixed) in `(n+m)^{O_k(1)} · 2^{O_k(n log log n / √log n)}` time.
> * Claude (Anthropic), *A 2^{o(n)} Time Algorithm for 3-SAT* (dated 26 Oct 2026). It gives a
>   deterministic #k-SAT algorithm in `2^{O(min{k² n log log n / √log n, k m / √log m})}` time. The
>   paper says that Lean's kernel and the independent checker nanoda checked the formalization, and
>   that no person was known to have checked it at the time of writing.
>
> *Status.* Neither claim had been peer-reviewed when this note was written. Anthropic's paper says
> that its result does not bear directly on P vs NP. OpenAI's paper notes that `2^{o(n)}` bounds do
> not transfer under general polynomial-time reductions, so its result does not give sub-exponential
> algorithms for all NP problems. Anthropic's paper says that, for 3-CNF with m = 5n, its bound
> beats `2^n` only when n > 10^10000.
>
> *Consequences for this report, if the claims hold:*
> * **Q1.** The implications below stay logically valid, but "ETH is false" no longer signals that
>   a premise is implausible. For k = o(n / log n) the conclusion, `2^{o(n)}`-time SAT, would
>   already hold. The conclusions for k = O(1), for k = O(log n) and for NP = coNP remain far
>   stronger than the new results.
> * **Q5.** ETH and SETH stop being barriers. The unconditional proof-complexity barrier does not
>   change.
> * **The new algorithms are not decisive-set algorithms.** They count with signed sums. Anthropic
>   rewrites tensor-network edges with an eight-square identity. OpenAI interpolates polynomials
>   over shared linear summaries. Anthropic's §2.2 notes that, on sparse expanders, every balanced
>   cut is crossed by Ω(n) bits, so fixing a cut tree in advance and enumerating its crossing bits
>   costs `2^{Ω(n)}`. That is the obstruction of §4.3 in another form. OpenAI's algorithm does
>   branch on the O(n / √log n) most frequent variables. Each branch still needs sub-exponential
>   algebraic counting, not an efficient propagator.
> * **Certificates.** Resolution refutations of random 3-CNF need size `2^{Ω(n)}`
>   (Chvátal–Szemerédi). So no polynomial-overhead translation turns runs of these algorithms into
>   resolution refutations. The algorithms decide satisfiability by counting and find a solution by
>   self-reduction. They give no short certificate of unsatisfiability, so NP vs coNP is untouched.
> * **Unaffected:** §§4–6, that is, the unconditional constructions, the Tseitin
>   characterizations, the SAT/UNSAT asymmetries and all experiments.

**Q1. If K(F) were provably small for every instance, what would follow?** It depends entirely on the
definition:

* *Semantic readings:* nothing, since K = 0 for all UNSAT formulas anyway.
* *Relative to an efficient sound P, static sets of size ≤ k(n):* SAT can be decided in
  `C(n, k)·2^k·poly = (2n)^{k}·poly` time by trying every set. So:
  * k = O(1) ⇒ **P = NP**;
  * k = O(log n) ⇒ quasi-polynomial SAT ⇒ **ETH is false**;
  * k = o(n / log n) ⇒ `2^{o(n)}` time ⇒ ETH is false.
* *UNSAT side:* the set B is a certificate of length k log n, checkable in 2^k·poly time.
  k = O(log n) for all UNSAT formulas would give a polynomially bounded proof system, hence
  **NP = coNP** (Cook–Reckhow).
* *For P = UP, or any bounded-width P:* the premise is **false**, unconditionally (§4.3).

**Q2. Is finding a decisive set hard?**
Yes:
* The existence of a weak UP-backdoor of any size is equivalent to satisfiability.
* Size-k detection is W[P]-complete for UP, pure literal and UP+PL (Szeider 2005).
* Strong Horn-backdoor detection is NP-hard and coNP-hard (Dilkina–Gomes–Sabharwal 2007, as cited
  by Gaspers–Szeider).
* Finding short resolution proofs is NP-hard (Atserias–Müller 2020).

**Q3. Can K be small while finding it takes exponential work?**
* Not for constant k: brute force takes `n^k 2^k`.
* For k = 20–100 on real instance sizes, `n^k` is astronomically large.
* W[P]-hardness says there is no `f(k)·poly(n)` algorithm unless FPT = W[P]. So the exponent must
  grow with k.
* Genuine `2^{Ω(n)}` finding cost requires k = Ω(n / log n).

**Q4. Would a polynomial-time decisive-information finder give a polynomial-time SAT algorithm?**
* Only if it always returns sets of size O(log n), and for UP that is impossible (§4.3).
* What is true, and known, is the *parameterized* version: SAT is FPT in the size of a strong
  Horn/2-CNF backdoor, in time O(2^k N) or O(3^k N) (Nishimura–Ragde–Szeider 2004, Thms 2–4). SAT is
  also polynomial for branch-width O(log n) (Alekhnovich–Razborov 2011).

**Q5. Which barriers apply?**
* **Proof-complexity lower bounds.** Every algorithm whose run is a resolution proof (DPLL, CDCL,
  UP-backdoor search) is unconditionally exponential on Tseitin expanders, pigeonhole and random
  3-CNF. Escaping requires stronger reasoning, e.g. algebraic (Gaussian elimination) or geometric
  (cutting/stabbing planes). Even for Res(⊕), superpolynomial lower bounds for general DAG-like
  proofs remain open (Efremenko–Garlík–Itsykson 2024).
* **The lower-bound direction is at least as hard as P ≠ NP.** If P = NP, a polynomial-time SAT
  algorithm is itself a sound propagator with K ≡ 0. So proving "K is large for *every* efficient
  P" would prove P ≠ NP. Conversely, NP ≠ coNP would already rule out universally logarithmic
  strong backdoors for every efficient P, because the backdoor would be a short proof. The converse
  of that last implication is *not* claimed: a general proof system need not be representable as
  "a small variable set plus exhaustive branching plus an efficient P".
* **Non-automatability.** Even when a small K or a short proof exists, finding it is hard (Q2, Q3).
* **ETH/SETH** (Impagliazzo–Paturi 2001; Impagliazzo–Paturi–Zane 2001). These make "universally small
  K" implausible, but they are conditional. *Update 2026-10-27: both are now claimed to be false
  (see the note at the start of this section), so they no longer count as evidence here.*
* **Relativization, natural proofs, algebrization** (Baker–Gill–Solovay 1975; Razborov–Rudich 1997;
  Aaronson–Wigderson 2009). These constrain *proofs of P ≠ NP*:
  * an argument that treats the propagator as a black box relativizes;
  * natural proofs applies only if an argument uses a representation-independent property of
    Boolean functions that is constructive, large, and useful against circuits. A syntactic
    predictor of one CNF encoding is not automatically such a property, since equivalent encodings
    give different features. If a structural argument is lifted to circuit lower bounds in that
    form, it meets this barrier;
  * arithmetization-style arguments algebrize.
  They do not block the "K small ⇒ algorithm" direction. That direction is blocked by the plain fact
  that nobody has such an algorithm, and by the unconditional lower bounds against every
  resolution-based one.

**Q6. Does this attack P vs NP, or explain solver behaviour?** It explains solver behaviour, and it
is the established explanation: WGS introduced backdoors to explain heavy-tailed runtimes and the
success of solvers on structured instances. Every sharp version is one of three things:
* a known concept (backdoors, tree-like resolution);
* unconditionally false (UP-based universal bounds);
* a statement at least as strong as refuting ETH or proving NP = coNP (or, in the lower-bound
  direction, at least as hard as proving P ≠ NP), with no new handle.

The informational framing hides the computational content. The SAT/UNSAT answer is a single bit fully
determined by `F`, so "decisive information" is only meaningful relative to a verifier, and choosing
a verifier *is* choosing a proof system.

---

## 8. Novelty assessment (brutally honest)

* **Well known.** Backbones (1999), weak and strong backdoors (2003), backdoor trees (2008), backdoor
  depth (2021–24), learning-sensitive backdoors (2009), restricted branching (2009), the equivalence
  "decision trees for the falsified-clause search ≡ tree-like resolution" (folklore, written down in
  1995), the width lower-bound method (2001), non-automatability (2008, 2020), structural parameters
  (1982–2011), independent supports and definability (2016), feature-based hardness prediction (2004,
  2008), and GNN/WL limits (2026). "Large instances contain little effective information" is the
  *premise* of backdoor research, and empirically true for industrial instances (WGS 2003, Table 2).
* **Rediscoveries.** K(F) is the WGS strong backdoor relative to UP. "Decisive information for UNSAT"
  is proof depth or size. "Information bits" become query complexity under a restricted query
  language, which is again a proof system.
* **Possibly unexplored, but minor.**
  * Theorem 4.4, especially the exact static/adaptive/SAT/UNSAT picture for Tseitin under **UP**, with
    `g_forest` as an edge-deletion variant of the Galesi–Talebanfard–Torán depth game. A targeted
    search did not find it stated anywhere. That search covered OCR of both Kullmann hardness papers,
    arXiv full text for "Tseitin strong backdoor" / "Tseitin cyclomatic backdoor", and general web
    search. Kullmann's 1999 report even flags a Tseitin hardness calculation as worthwhile future
    work. The search tools were partly rate-limited, so this is a negative search result, not proof
    of novelty. It is likely folklore-level.
    *Update 2026-11-29 (§8.1):* the upper bound `sb_UP ≤ c` in part 1 is implied by published
    theorems (Laitinen–Junttila–Niemelä 2012; Gwynne–Kullmann 2014). The exact equalities, part 3 for
    UP (`dt_UP = g_forest`), the bounds in part 5 and C1 were still not found.
  * *(Added 2026-11-29.)* The identification `g_edgeless = χ'_r(G) = td(L(G))`, hence **Tseitin
    resolution depth = edge-ranking number**, and the (conditional) NP-hardness corollary. It is a one-line
    consequence of Galesi–Talebanfard–Torán Thm 10 that they do not state (§8.1).
  * *(Added 2026-11-30.)* **Theorem C1**: the exact value
    `g_forest(C_k × K₂) = 2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉`, i.e. the exact adaptive UP decision depth of
    odd Tseitin formulas on circular ladders, proved by a weight (potential) function and a halving
    lemma (§6). The search of §8.1 did not find it, and it differs from the known vertex-rank formula
    of P₂ × P_n. The proof has not yet had an external reader.
  * The observation that for Tseitin, satisfiable twins are *harder* than unsatisfiable ones in UP
    decision depth.
  * **Matched-statistics adversarial benchmarks** with exact decisive measures, as a test harness for
    learned SAT predictors (complementary to Peltonen–Wattenhofer's theoretical WL result).
* **Closest existing research.** Williams–Gomes–Selman 2003; Kilby et al. 2005 (strong-backdoor size
  accounts for about 60% of hardness variance among instances with strong backdoors of size < 4,
  while weak-backdoor size shows no correlation); Samer–Szeider 2008; Kullmann 1999/2004;
  Ansótegui et al. 2008; Mählmann et al. 2021 and Dreier et al. 2024; Dilkina et al. 2009;
  Järvisalo–Junttila 2009; Lovász et al. 1995; Galesi et al. 2020; Ben-Sasson–Wigderson 2001;
  Peltonen–Wattenhofer 2026.
* **Strongest counterexample.** Tseitin formulas on expanders against their ladder counterparts and
  their satisfiable twins.
  * Every UP-based K is Θ(n) on expanders.
  * The ladder counterpart has identical local count statistics, identical 1-WL colours and identical
    static K, but adaptive K Θ(log n).
  * The satisfiable twin shares the entire unsigned structure, the polarity counts and the
    sign-blind 1-WL colours, but has a different outcome.
  * Gaussian elimination solves all of them with K = 0.

  So K is not small, not predictive of hardness, not predictable from local statistics, and not
  intrinsic to the problem.
* **Is there a publishable question?** Yes, a modest one: a short paper or workshop note on
  "unit-propagation decision depth of parity formulas as a graph game", possibly with the complexity
  of computing `g_forest`, exact values for graph families (now including the proved ladder formula,
  Theorem C1), and the twin asymmetry. It is **not** a P vs NP result.
* **Smallest concrete theorem to attempt.** Prove Conjecture C1 (done 2026-11-30: Theorem C1,
  §6), and prove `Ω(tw(G)) ≤ g_forest(G) ≤ O(tw(G)·log v)` for bounded-degree G.
  * The lower bound is now proved, in the form `tw ≤ g_forest + 1` for every G (S5, 2026-11-29). The
    upper bound needs bounded degree: the friendship graph has tw = 2 and `g_forest = n` (C3).
  * The upper bound should follow from balanced separators.
  * The other natural open problem is the complexity of `g_forest`: is it NP-hard (§8.1, §9)?

### 8.1 Prior-art check (2026-11-29)

Source: `results/prior_art/literature_report.md`, which lists the queries, the full texts that were
read and those that could not be accessed. Supporting computations are in §5.10.
**This is a negative search result, not proof of novelty.** The search used general web search,
arXiv, ECCC and publisher pages, not Google Scholar or DBLP full text. Coverage of papers citing
Galesi–Talebanfard–Torán (GTT) is incomplete.

**Verdicts on Theorem 4.4, S4, C1 and C3.**
* **(A) Static picture: partly known.** `sb_UP(T(G, χ)) ≤ c` is implied by published theorems:
  * Laitinen–Junttila–Niemelä (CP 2012), Thm 1: XOR systems with an acyclic incidence graph are
    UP-deducible;
  * Gwynne–Kullmann (LATA 2014), Thm 4.6 and Lemma 7.1: the direct encoding of an acyclic XOR system
    is propagation-complete.

  Fixing a feedback edge set makes the incidence graph a forest. What was **not found**: the
  equality `sb_UP = c` for every charge, and the SAT-side statements `wb_UP = dt_UP = c` for even
  charge.
* **(B) `dt_UP(odd) = g_forest`: not found.** The UP-free analogue (`dt_none` = resolution depth =
  `g_edgeless`) is GTT Thm 10. Beyersdorff–Kullmann (arXiv 1310.7627 v2, §9.2, Lemma 9.6) use the
  same move: delete an edge, then keep one component. But they score it differently (Kullmann
  hardness, a Horton–Strahler / Prover–Delayer measure, not depth), and their game ends at a single
  vertex, not at a tree. That version is a draft containing "XXX" placeholders.
* **(C) `1 + ⌈log₂ c⌉ ≤ g_forest ≤ c`, ladder values and C1: not found.** The ladder formula is not
  the known vertex-rank formula of P₂ × P_n: for k = 1..32, C1 gives 2, 3, 4, 5, 6, 6, 7, 7, 8, 8, …
  against 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, …. The prism edge ranks (7, 9, 9 for k = 4, 5, 6) exceed
  `g_forest` (5, 6, 6). *(2026-11-30: C1 is now proved, Theorem C1 in §6.)*
* **(D) SAT/UNSAT twin asymmetry: not found as stated.** Related SAT-side hardness results concern
  size or branching-program representations, not UP decision depth:
  * Glinskih–Itsykson (MFCS 2017; ToCS 2021);
  * Itsykson–Riazanov–Sagunov–Smirnov (ECCC TR19-178);
  * a 2026 TCS paper on WalkSAT vs DPLL, which was not accessed (HTTP 403).

**What `g_edgeless` and `g_forest` are.**
* **`g_edgeless` = edge-ranking number χ'_r(G) = td(L(G))** (treedepth of the line graph). The
  recursions are identical, since L(G) − w_e = L(G − e) and the components correspond (GTT Prop. 12).
  1119 exact checks agree (§5.10). With GTT Thm 10, this gives **Tseitin resolution depth = χ'_r(G)**.
  GTT state the width and space analogues (tw(L(G)) + 1 and pw(L(G)) + 1; their Cor. 16 and Cor. 20)
  but never mention treedepth or ranking (full-text grep). No other source stating it was found.
* **Our corollary (conditional, restated 2026-11-30):** given a graph G, deciding "the resolution
  depth of T(G, χ) is ≤ k" is NP-hard. This combines GTT Thm 10 with Lam–Yue (1998), *Edge ranking of
  graphs is hard*. Two caveats:
  * Only the title and citations of Lam–Yue were seen; **its full text was not accessed**, so the
    exact hypotheses of their hardness result are unverified. The corollary stands or falls with it.
  * The input here is the *graph*. If the input is the *CNF*, the formula has Σ 2^{d(x)−1} clauses,
    so the reduction is polynomial only when the maximum degree is O(log |V|). Hardness for CNF input
    therefore needs edge ranking to be NP-hard on such graphs, which we have not checked. Edge ranking is polynomial on trees (de la Torre–Greenlaw–Schäffer 1995; linear time:
  Lam–Yue 2001).
* **`g_forest`: no known parameter found under any name.** The nearest matches are:
  * elimination distance (Bulian–Dawar) of L(G) to line graphs of forests, which agrees up to +1
    (only on graphs with a triangle; smallest C₃);
  * matroid deletion depth `dd(M(G)) − 1` (DeVos–Kwon–Oum), which is a lower bound and differs
    (bowtie 2 vs 1; friendship graph n vs 1);
  * edge ranking, which is an upper bound and differs (C_n: 1 vs 1 + ⌈log₂ n⌉).

  Also checked and different: vertex elimination distance to a forest, cycle rank, bridge-depth
  (Bougeret–Jansen–Sau), and GTT's ec/iec.
* **Complexity of `g_forest` (our derivation, not literature).**
  * `g_forest` is unchanged by removing pendant trees and by suppressing degree-2 vertices: deleting
    any edge of a degree-2 thread is equivalent to deleting the whole thread. So it depends only on
    the reduced multigraph, which has ≤ 2(c − 1) vertices and ≤ 3(c − 1) edges for c ≥ 2. It is
    therefore computable in `2^{O(c)}·poly` time.
  * Since `c ≤ 2^{g_forest − 1}`, it is FPT in its own value, with doubly exponential dependence.
  * NP-hardness does **not** follow from Lam–Yue, whose base case is "edgeless", and is **open** as
    far as we found.

**Effect on the novelty bullets above.** The UP-side content (B, C, D, the exact equalities in A,
C1 (now Theorem C1), S5) and the edge-ranking identification remain candidates for a short note. The upper bound in
(A) must be credited to Laitinen–Junttila–Niemelä and Gwynne–Kullmann. Any note should present
`g_forest` as an edge-deletion elimination distance (of L(G) to line graphs of forests, up to +1) and
cite Bulian–Dawar and the ranking literature.

---

## 9. A concrete next research problem

**Problem.** Characterize `g_forest(G)`: the fewest adaptively chosen edge queries after which unit
propagation refutes the Tseitin formula of `G`.

Why this problem:
* it is where the hypothesis lives in its cleanest non-trivial form (static K = cyclomatic number,
  adaptive K = this game);
* it needs no complexity-theory machinery to start;
* the code already exists.

Suggested steps:

1. **Exhaustive data.** Compute `g_forest` for all connected cubic graphs up to 16–18 vertices
   (generate them with `nauty`'s `geng -c -d3 -D3`, or `networkx.graph_atlas_g()` for ≤ 7 vertices),
   using `tseitin_game.forest_game_value`. Record treewidth, pathwidth, cyclomatic number, girth,
   edge expansion and bisection width.
   *Done 2026-11-29 up to 16 vertices (§5.10): all 4681 connected cubic graphs on 4–16 vertices and
   all connected graphs on ≤ 7 vertices. 18 vertices (41301 cubic graphs) remains.*
2. **Conjecture mining.** Test `g_forest` against `tw`, `pw`, `log c` and bisection width. Test
   whether, **for bounded maximum degree**, `g_edgeless − g_forest ≤ ⌈log₂ v⌉ + O(1)`: how much does
   UP save over no propagation? The degree bound is needed: stars `K_{1,d}` give an excess of
   `d − ⌈log₂(d+1)⌉` (§5.10). *Partly done 2026-11-29:* `tw ≤ g_forest` is proved (S5); bisection
   width is the best predictor on cubic graphs; the gap test holds with excess ≤ 0 on cubic graphs
   with ≤ 14 vertices.
3. **Prove the small things.**
   * C1 (ladders): *done 2026-11-30* (Theorem C1, §6), by a weight-function (potential) argument
     rather than a plain induction on segments; exact values independently confirmed to k = 34.
   * The lower bound `1 + ⌈log₂ c⌉` (done).
   * `tw ≤ g_forest + 1`, and `tw ≤ g_forest` for c ≥ 2 (done 2026-11-29, S5).
   * `g_forest(G) ≥ (edge expansion)·(v/2) − O(1)` by a giant-component argument.
4. **Complexity of the parameter.** Is computing `g_forest` NP-hard? PSPACE-hard? Is it FPT in
   treewidth? Before claiming novelty, check graph-searching and elimination-distance literature, in
   particular edge-ranking and elimination distance to forests.
   *Update 2026-11-29 (§8.1):* the literature check is done. Its outcome: `g_edgeless` is edge
   ranking, which is NP-hard (Lam–Yue 1998), and no match for `g_forest` was found.
   **Open problem: is computing `g_forest` NP-hard?** Known upper bound: `2^{O(c)}·poly` time, because
   `g_forest` depends only on the 2-core with degree-2 vertices suppressed (≤ 3(c − 1) edges). The
   Lam–Yue reduction does not transfer, because its base case is "edgeless", not "forest".
   *Status 2026-11-30:* with C1 proved, the two main open problems here are (i) whether computing
   `g_forest` is NP-hard, and (ii) the upper bound `g_forest = O(tw·log v)` for graphs of bounded
   degree (C3, §8).
5. **Change the propagator.** Repeat with `P = UP + Gaussian elimination` restricted to *local* XOR
   reasoning (e.g. Gaussian elimination only within windows of size w). This interpolates between
   `g_forest` and 0, and is a toy model of what hybrid solvers such as CryptoMiniSat buy.

Alternative problem, more empirical: build a **matched-statistics benchmark**, i.e. pairs with equal
signatures and WL colours but different exact `sb_UP`/`dt_UP`/status. Measure how learned predictors
(SATzilla-style features, NeuroSAT-style GNNs) fail on it. The generators and exact labels are in
`adversarial.py` and `experiments.py`.

---

## 10. References

Links are the primary pages. "(unverified detail)" marks claims whose bibliography was confirmed but
whose exact statement I could not check in the full text during this investigation.

**Backdoors, backbones, hardness measures**
- Williams, Gomes, Selman. *Backdoors to typical case complexity.* IJCAI 2003, 1173–1178. https://www.cs.cornell.edu/selman/papers/pdf/03.ijcai.backdoors.pdf (Defs. 2.2–2.4; Table 2.)
- Kilby, Slaney, Thiébaux, Walsh. *Backbones and backdoors in satisfiability.* AAAI 2005, 1368–1373. http://www.cse.unsw.edu.au/~tw/kstwaaai05.pdf
- Nishimura, Ragde, Szeider. *Detecting backdoor sets with respect to Horn and binary clauses.* SAT 2004, 96–103. http://web.archive.org/web/20170808201906/http://www.kr.tuwien.ac.at/drm/szeider/papers/horn.pdf
- Szeider. *Backdoor sets for DLL subsolvers.* J. Automated Reasoning 35:73–88, 2005. https://doi.org/10.1007/s10817-005-9007-9 (theorem numbering taken from the survey restatement)
- Gaspers, Szeider. *Backdoors to satisfaction.* arXiv:1110.6387. https://arxiv.org/abs/1110.6387 (book venue unverified)
- Samer, Szeider. *Backdoor trees.* AAAI 2008, 363–368. (abstract only; unverified detail)
- Dilkina, Gomes, Sabharwal. *Backdoors in the context of learning.* SAT 2009, LNCS 5584, 73–79. https://doi.org/10.1007/978-3-642-02777-2_9
- Dilkina, Gomes, Sabharwal. *Tradeoffs in the complexity of backdoor detection.* CP 2007, LNCS 4741, 256–270. (as cited by Gaspers–Szeider)
- Monasson, Zecchina, Kirkpatrick, Selman, Troyansky. *Determining computational complexity from characteristic "phase transitions".* Nature 400:133–137, 1999. https://doi.org/10.1038/22055
- Hemaspaandra, Narváez. *The opacity of backbones.* AAAI 2017. https://doi.org/10.1609/aaai.v31i1.11134
- Janota, Lynce, Marques-Silva. *Algorithms for computing backbones of propositional formulae.* AI Communications 28(2):161–177, 2015. https://doi.org/10.3233/AIC-140640
- Kullmann. *Investigating a general hierarchy of polynomially decidable classes of CNF's based on short tree-like resolution proofs.* ECCC TR99-041, 1999. https://eccc.weizmann.ac.il/report/1999/041/ (Def. 3.14: r_k, with r_1 = UP; Thm 4.3: hardness = minimal leveled height of DPL trees)
- Kullmann. *Upper and lower bounds on the complexity of generalised resolution and generalised constraint satisfaction problems.* Annals of Math. and AI 40(3–4):303–352, 2004. (Thm 5.14: 2^h ≤ tree-like size ≤ (n+1)^h)
- Beyersdorff, Kullmann. *Hardness measures and resolution lower bounds.* arXiv:1310.7627. https://arxiv.org/abs/1310.7627 (Def. 2.3: hardness = minimal Horton–Strahler number of tree refutations; hd ≤ depth)
- Gwynne, Kullmann. *Generalising unit-refutation completeness and SLUR via nested input resolution.* J. Automated Reasoning 52(1):31–65, 2014. https://arxiv.org/abs/1204.6529
- del Val. *Tractable databases: how to make propositional unit resolution complete through compilation.* KR 1994, 551–561. (bibliography only)
- Bordeaux, Marques-Silva. *Knowledge compilation with empowerment.* SOFSEM 2012, LNCS 7147, 612–624. https://doi.org/10.1007/978-3-642-27660-6_50 (Def. 1: propagation completeness)
- Ansótegui, Bonet, Levy, Manyà. *Measuring the hardness of SAT instances.* AAAI 2008, 222–228. (bibliography only; the specific inequalities were not verified)
- Järvisalo, Junttila. *Limitations of restricted branching in clause learning.* Constraints 14(3):325–356, 2009. https://doi.org/10.1007/s10601-008-9062-z (input variables form a strong UP-backdoor; input-restricted CDCL and DPLL are incomparable)
- Mählmann, Siebertz, Vigny. *Recursive backdoors for SAT.* MFCS 2021, LIPIcs 202:73. https://doi.org/10.4230/LIPIcs.MFCS.2021.73 (Def. 3.1: strong recursive backdoor depth with component splitting; strong detection FPT; weak detection W[2]-hard)
- Dreier, Ordyniak, Szeider. *SAT backdoors: depth beats size.* JCSS 142:103520, 2024. https://doi.org/10.1016/j.jcss.2024.103520 (bibliography only)
- Mull, Fremont, Seshia. *On the hardness of SAT with community structure.* SAT 2016, LNCS 9710, 141–159. https://doi.org/10.1007/978-3-319-40970-2_10 (bibliography only; construction not verified)
- Zulkoski, Martins, Wintersteiger, Robere, Liang, Czarnecki, Ganesh. *Learning-sensitive backdoors with restarts.* CP 2018, LNCS 11008, 453–469. https://doi.org/10.1007/978-3-319-98334-9_30 (bibliography only)
- Interian. *Backdoor sets for random 3-SAT.* SAT 2003. (bibliography only)
- Lynce, Marques-Silva. *Hidden structure in unsatisfiable random 3-SAT: an empirical study.* ICTAI 2004, 246–251. https://doi.org/10.1109/ICTAI.2004.68 (bibliography only)
- Gaspers, Szeider. *Strong backdoors to bounded treewidth SAT.* arXiv:1204.6233. https://arxiv.org/abs/1204.6233
- Singh, Liew, Vinyals, Ganesh. *Proofdoors and efficiency of CDCL solvers.* arXiv:2603.26286, 2026. https://arxiv.org/abs/2603.26286 (a related but distinct, proof-decomposition-based "witness of easiness")

**Query complexity, proof complexity, solvers, barriers**
- Buhrman, de Wolf. *Complexity measures and decision tree complexity: a survey.* TCS 288:21–43, 2002. https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf
- Huang. *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture.* Annals of Math. 190(3):949–955, 2019. https://arxiv.org/abs/1907.00847
- Lovász, Naor, Newman, Wigderson. *Search problems in the decision tree model.* SIAM J. Discrete Math. 8:119–132, 1995. http://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/MONI/search.pdf
- Cook, Reckhow. *The relative efficiency of propositional proof systems.* J. Symbolic Logic 44(1):36–50, 1979. https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf
- Haken. *The intractability of resolution.* TCS 39:297–308, 1985. https://doi.org/10.1016/0304-3975(85)90144-6
- Urquhart. *Hard examples for resolution.* JACM 34(1):209–219, 1987. https://doi.org/10.1145/7531.8928
- Chvátal, Szemerédi. *Many hard examples for resolution.* JACM 35(4):759–768, 1988. https://doi.org/10.1145/48014.48016
- Ben-Sasson, Wigderson. *Short proofs are narrow — resolution made simple.* JACM 48(2):149–169, 2001. https://doi.org/10.1145/375827.375835 (exact constants unverified)
- Ben-Sasson, Impagliazzo, Wigderson. *Near optimal separation of tree-like and general resolution.* Combinatorica 24(4):585–603, 2004. https://doi.org/10.1007/s00493-004-0036-5
- Urquhart. *The depth of resolution proofs.* Studia Logica 99:349–364, 2011. https://doi.org/10.1007/s11225-011-9356-9
- Galesi, Talebanfard, Torán. *Cops-robber games and the resolution of Tseitin formulas.* ACM TOCT 12(2):9, 2020. https://doi.org/10.1145/3378667 ; full text read as ECCC TR18-170: https://eccc.weizmann.ac.il/report/2018/170 (Def. 4, Def. 5, Thm 10, Prop. 12, Cor. 16, Cor. 20)
- Beame, Kautz, Sabharwal. *Towards understanding and harnessing the potential of clause learning.* JAIR 22:319–351, 2004. https://doi.org/10.1613/jair.1410
- Pipatsrisawat, Darwiche. *On the power of clause-learning SAT solvers as resolution engines.* AIJ 175(2):512–525, 2011. https://doi.org/10.1016/j.artint.2010.10.002
- Atserias, Fichte, Thurley. *Clause-learning algorithms with many restarts and bounded-width resolution.* JAIR 40:353–373, 2011. https://doi.org/10.1613/jair.3152
- Nordström. *On the interplay between proof complexity and SAT solving.* ACM SIGLOG News 2(3), 2015. https://doi.org/10.1145/2815493.2815497
- Alekhnovich, Razborov. *Resolution is not automatizable unless W[P] is tractable.* SICOMP 38(4):1347–1363, 2008. https://doi.org/10.1137/06066850X
- Atserias, Müller. *Automating resolution is NP-hard.* JACM 67(5):31, 2020. https://doi.org/10.1145/3409472
- Beame, Pitassi. *Simplified and improved resolution lower bounds.* FOCS 1996. https://doi.org/10.1109/SFCS.1996.548486 (quasi-automatability statement unverified)
- Berkholz. *On the complexity of finding narrow proofs.* FOCS 2012. https://doi.org/10.1109/FOCS.2012.48 (content unverified)
- Itsykson, Sokolov. *Lower bounds for splittings by linear combinations.* MFCS 2014. https://doi.org/10.1007/978-3-662-44465-8_32 ; *Resolution over linear equations modulo two.* APAL 171(1):102722, 2020. https://doi.org/10.1016/j.apal.2019.102722 (bibliography only)
- Efremenko, Garlík, Itsykson. *Lower bounds for regular resolution over parities.* STOC 2024. https://doi.org/10.1145/3618260.3649652
- Beame, Fleming, Impagliazzo, Kolokolova, Pankratov, Pitassi, Robere. *Stabbing planes.* ITCS 2018. https://doi.org/10.4230/LIPIcs.ITCS.2018.10
- Impagliazzo, Paturi. *On the complexity of k-SAT.* JCSS 62(2):367–375, 2001. https://doi.org/10.1006/jcss.2000.1727
- Impagliazzo, Paturi, Zane. *Which problems have strongly exponential complexity?* JCSS 63(4):512–530, 2001. https://cseweb.ucsd.edu/~russell/ipz.pdf
- OpenAI. *The Exponential Time Hypothesis is False.* Preprint, 17 Oct 2026, revised 25 Oct 2026. https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026 (Lean challenge statement: `lean/ComparatorChallenges/SubexponentialSAT.lean` in the same repository; claim not yet peer-reviewed)
- Claude (Anthropic). *A 2^{o(n)} Time Algorithm for 3-SAT.* Preprint, 26 Oct 2026. https://github.com/anthropics/formal-math/tree/main/eth (paper and Lean 4 formalization; claim not yet peer-reviewed)
- Baker, Gill, Solovay. *Relativizations of the P =? NP question.* SICOMP 4(4):431–442, 1975. https://doi.org/10.1137/0204037
- Razborov, Rudich. *Natural proofs.* JCSS 55(1):24–35, 1997. https://doi.org/10.1006/jcss.1997.1494
- Aaronson, Wigderson. *Algebrization: a new barrier in complexity theory.* ACM TOCT 1(1):2, 2009. https://doi.org/10.1145/1490270.1490272

**Structure, dependencies, compilation, prediction**
- Freuder. *A sufficient condition for backtrack-free search.* JACM 29(1):24–32, 1982. https://doi.org/10.1145/322290.322292
- Samer, Szeider. *Algorithms for propositional model counting.* J. Discrete Algorithms 8(1):50–64, 2010. https://www.ac.tuwien.ac.at/files/pub/SamerSzeider10.pdf
- Alekhnovich, Razborov. *Satisfiability, branch-width and Tseitin tautologies.* Computational Complexity 20(4):649–678, 2011. http://people.cs.uchicago.edu/~razborov/files/automat_pos.pdf (Thms 2.3, 2.12)
- Atserias, Dalmau. *A combinatorial characterization of resolution width.* JCSS 74(3):323–334, 2008. https://www.cs.upc.edu/~atserias/papers/width/submitted.pdf
- Ferrara, Pan, Vardi. *Treewidth in verification: local vs. global.* LPAR 2005. http://www.cs.rice.edu/~vardi/papers/lpar052.pdf
- Bodlaender. *NC-algorithms for graphs with small treewidth.* WG 1988, LNCS 344. https://doi.org/10.1007/3-540-50728-0_32 (content unverified)
- Darwiche. *Decomposable negation normal form.* JACM 48(4):608–647, 2001. https://doi.org/10.1145/502090.502091 (bound unverified)
- Darwiche, Marquis. *A knowledge compilation map.* JAIR 17:229–264, 2002. https://arxiv.org/abs/1106.1819
- Lagniez, Lonca, Marquis. *Improving model counting by leveraging definability.* IJCAI 2016, 751–757. https://www.ijcai.org/Proceedings/16/Papers/112.pdf
- Ivrii, Malik, Meel, Vardi. *On computing minimal independent support and its applications to sampling and counting.* Constraints 21(1):41–58, 2016. https://doi.org/10.1007/s10601-015-9204-z
- Eén, Biere. *Effective preprocessing in SAT through variable and clause elimination.* SAT 2005. https://fmv.jku.at/papers/EenBiere-SAT05.pdf
- Soos, Nohl, Castelluccia. *Extending SAT solvers to cryptographic problems.* SAT 2009. https://doi.org/10.1007/978-3-642-02777-2_24
- Tseitin. *On the complexity of derivation in propositional calculus.* 1968; reprinted in *Automation of Reasoning 2*, Springer 1983, 466–483. https://doi.org/10.1007/978-3-642-81955-1_28
- Nudelman, Leyton-Brown, Hoos, Devkar, Shoham. *Understanding random SAT: beyond the clauses-to-variables ratio.* CP 2004. https://www.cs.ubc.ca/~kevinlb/papers/RandomSAT.pdf
- Xu, Hutter, Hoos, Leyton-Brown. *SATzilla: portfolio-based algorithm selection for SAT.* JAIR 32:565–606, 2008. https://arxiv.org/abs/1111.2249
- Ansótegui, Giráldez-Cru, Levy. *The community structure of SAT formulas.* SAT 2012. https://web.iiia.csic.es/~levy/papers/SAT12.pdf
- Achlioptas, Ricci-Tersenghi. *On the solution-space geometry of random constraint satisfaction problems.* STOC 2006. https://arxiv.org/abs/cs/0611052
- Selsam et al. *Learning a SAT solver from single-bit supervision.* ICLR 2019. https://arxiv.org/abs/1802.03685
- Peltonen, Wattenhofer. *On the expressive power of GNNs for Boolean satisfiability.* ICLR 2026. https://arxiv.org/abs/2602.08745 (Thm 5.3, Cor. 5.5)

**Prior-art check (added 2026-11-29; details and access notes in `results/prior_art/literature_report.md`)**
- Laitinen, Junttila, Niemelä. *Classifying and propagating parity constraints.* CP 2012. https://arxiv.org/abs/1406.4698 (Thm 1)
- Gwynne, Kullmann. *On SAT representations of XOR constraints.* LATA 2014. https://arxiv.org/abs/1309.3060 (Thm 4.6, Lemma 7.1, Ex. 7.2–7.3)
- Gwynne, Kullmann. *A framework for good SAT translations, with applications to CNF representations of XOR constraints.* https://arxiv.org/abs/1406.7398
- Beyersdorff, Kullmann. *Hardness measures and resolution lower bounds*, arXiv:1310.7627 v2 (draft), §9.2, Lemmas 9.6–9.7; *Unified characterisations of resolution hardness measures*, SAT 2014. https://arxiv.org/abs/1310.7627
- DeVos, Kwon, Oum. *Branch-depth: generalizing tree-depth of graphs.* European J. Combin. 2020. https://arxiv.org/abs/1903.11988 (§5.2, deletion-depth)
- Lam, Yue. *Edge ranking of graphs is hard.* Discrete Appl. Math. 85:71–86, 1998. https://doi.org/10.1016/S0166-218X(98)00029-8 (full text not accessed)
- Lam, Yue. *Optimal edge ranking of trees in linear time.* Algorithmica 30:12–33, 2001. https://doi.org/10.1007/s004530010076
- de la Torre, Greenlaw, Schäffer. *Optimal edge ranking of trees in polynomial time.* Algorithmica 13:592–618, 1995. https://doi.org/10.1007/BF01189071
- Mozes, Onak, Weimann. *Finding an optimal tree searching strategy in linear time.* SODA 2008. https://www.cs.haifa.ac.il/~oren/Publications/BST.pdf
- Giannopoulou, Hunter, Thilikos. *LIFO-search: a min–max theorem and a searching game for cycle-rank and tree-depth.* Discrete Appl. Math. 160, 2012. (no link checked)
- Novotny, Ortiz, Narayan. *Minimal k-rankings and the rank number of P₂ⁿ.* IPL 109:193–198, 2009. (ladder formula quoted second-hand from Richter et al., DMGT: https://www.dmgt.uz.zgora.pl/publish/article.php?doi=1739 ; not verified in the original)
- Ortiz, Zemke, King, Narayan, Horňák. *Minimal k-rankings for prism graphs.* Involve 3(2):183–190, 2010. https://msp.org/involve/2010/3-2/p04.xhtml (formula not accessed)
- Bougeret, Jansen, Sau. *Bridge-depth characterizes which minor-closed structural parameterizations of vertex cover admit a polynomial kernel.* ICALP 2020; SIDMA 2022. https://arxiv.org/abs/2004.12865
- Bulian, Dawar. *Graph isomorphism parameterized by elimination distance to bounded degree*, Algorithmica 2016; *Fixed-parameter tractable distances to sparse graph classes*, Algorithmica 2017. (no link checked)
- Jansen, de Kroon, Włodarczyk. *Vertex deletion parameterized by elimination distance and even less.* STOC 2021. https://arxiv.org/abs/2103.09715
- Agrawal et al. *Deleting, eliminating and decomposing to hereditary classes are all FPT-equivalent.* SODA 2022. https://arxiv.org/abs/2104.09950
- Dekker, Jansen. *Kernelization for feedback vertex set via elimination distance to a forest.* https://arxiv.org/abs/2206.04387
- Glinskih, Itsykson. *Satisfiable Tseitin formulas are hard for nondeterministic read-once branching programs*, MFCS 2017; *On Tseitin formulas, read-once branching programs and treewidth*, ToCS 2021. https://eccc.weizmann.ac.il/report/2019/020/
- Itsykson, Riazanov, Sagunov, Smirnov. *Almost tight lower bounds on regular resolution refutations of Tseitin formulas for all constant-degree graphs.* ECCC TR19-178. (abstract only)
- Itsykson, Smirnov. *Resolution is automatable on Tseitin formulas.* ECCC TR26-332, 2026. https://eccc.weizmann.ac.il/report/2026/332/
- *Separation between WalkSAT and DPLL.* Theoretical Computer Science, 2026. https://www.sciencedirect.com/science/article/abs/pii/S030439752600486X (not accessed; authors unverified)
- Harary. *A characterization of block-graphs.* Canad. Math. Bull. 6, 1963. Whitney. *Congruent graphs and the connectivity of graphs.* Amer. J. Math. 54, 1932. (bibliography only)
- OEIS A002851, number of connected cubic graphs on 2n vertices. https://oeis.org/A002851
