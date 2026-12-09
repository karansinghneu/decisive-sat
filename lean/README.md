# Decisive-SAT Lean audit: the 2-core Gauss-cover upper bound

An independent, machine-checked (Lean 4 + Mathlib) audit of the main results of
`investigations/.../theory/GAUSS_COVER_PROOF.md` — the target `GC_K1` / "Corollary 2"
and its dependencies (Lemma D, Lemma Peel, Theorem 1).

> **Audit bottom line.** `GC_K1` (the paper's name for the result; in Lean it is `theorem1`
> together with `cor2_i`/`cor2_ii`/`cor2_c_bound`) and all its dependencies are **fully
> machine-checked, with
> zero `sorry`s** (`lake build` reports no `sorry`; `#print axioms` shows `theorem1`, `cor2_i`,
> `cor2_ii`, `cor2_c_bound`, `lemmaD`, `lemmaPeel` depend only on
> `propext`/`Classical.choice`/`Quot.sound`). The formalization found **no mathematical error**
> in the paper's argument. Two structural prerequisites that Mathlib does not provide were built
> from scratch as self-contained, upstreamable developments: the 2-core **peeling theory**
> (`TwoCore.lean`) and **forest leaf existence** (`Forest.lean`). See `STATUS.md` for the
> per-item verdict.

## Environment / build

* Lean `v4.36.0`, Mathlib pinned to tag `v4.36.0` (prebuilt `.olean` cache via
  `lake exe cache get`). Toolchain installed with `elan`.
* Build: `lake build` (from this directory, with `~/.elan/bin` on `PATH`). First build loads
  the Mathlib cache; our eight files (seven `DecisiveSat/` modules + the `DecisiveSat.lean`
  root) compile in ~3–4 min total.
* Axiom check: `lake env lean` on a file with `#print axioms <name>` shows which results are
  sorry-free (only `propext, Classical.choice, Quot.sound`) versus which still depend on
  `sorryAx`.

## File guide

| File | Layer | Contents |
|------|-------|----------|
| `DecisiveSat/GraphCore.lean` | A (combinatorics) | finite simple graph, 2-core by edge-peeling, 2-core degree `d_v`, cyclomatic number `c`, covering number `cov(G,W)`, and **`cov_singleton` : `cov(G,{v}) = d_v − 1`** |
| `DecisiveSat/Sat.lean` | B (SAT semantics) | literals/clauses/CNF, partial assignment, residual clauses, unit propagation (`UPStep`/`UPReaches`/`IsUPFix`), forbid-encoding, parity classes, `Decided`, strong backdoor, `sbGauss` |
| `DecisiveSat/Formula.lean` | A/B bridge | the hybrid Tseitin formula `T(G,χ,W)`, incident edges, free degree |
| `DecisiveSat/ResidualAnalysis.lean` | B/C | the §1.4 residual-clause analysis, the simple-graph distinctness, the GF(2) parity-class bijection (`parity_forward`/`parity_backward`), and the "linear free-degree-1 vertex forces" lemma — all sorry-free |
| `DecisiveSat/TwoCore.lean` | A (upstreamable) | 2-core peeling-layer theory; the extremal engine `unit_vertex_exists` (an edge set with an edge outside the 2-core has a degree-1 vertex outside it), from the fixpoint definition — no cycle/walk machinery |
| `DecisiveSat/Forest.lean` | graph (upstreamable) | **`SimpleGraph.IsAcyclic.exists_degree_one`** (a finite acyclic graph with an edge has a leaf) and its `Finset`-incidence form `exists_card_filter_mem_one` |
| `DecisiveSat/Theorems.lean` | C | UP monotonicity + termination, non-vacuity of `sbGauss`, **Lemma D**, **Lemma Peel**, **Theorem 1**, **Corollary 2(i)(ii)** — all sorry-free |

## What is proved sorry-free

Confirmed by `#print axioms` (no `sorryAx`):

* **Layer A, fully.** All 2-core / cover definitions, and the combinatorial identity
  **`cov(G,{v}) = d_v − 1`** (`cov_singleton`) — the combinatorial half of Corollary 2(i).
* **Layer B definitions.** All SAT-semantics definitions typecheck.
* **UP is sound and terminating.** `UPReaches_extends` (UP only adds assignments) and
  `exists_UP_fixpoint` (UP reaches a fixpoint — each unit step assigns a new variable).
* **Non-vacuity of `sbGauss`.** `decided_of_total`, `isStrongBackdoor_univ`, `sbGauss_le_card`:
  the full variable set is always a strong backdoor, so `sbGauss` is a genuine minimum over a
  nonempty set (`sbGauss ≤ |E|`). This rules out the theorem being vacuously true via
  `sInf ∅ = 0`.
* **Residual-clause analysis (§1.4).** `freeLits_forbidClause` (the residual of a vertex's
  forbid-clause is the forbid-clause on its *free* incident edges) and `card_freeLits_forbidClause`.
* **Lemma D, steps 1–3 (the qualitative crux).** `freeDeg_ge_two_of_surviving`: at a
  conflict-free UP fixpoint, every surviving clause comes from a vertex of **free degree ≥ 2**
  (free degree 0 ⇒ a falsified clause = CONFLICT; free degree 1 ⇒ a unit clause,
  contradicting the fixpoint). This is the heart of the paper's Lemma D.
* **Lemma D, step 4 (simple-graph distinctness).** `freeInc_distinct` (via `incEdges_inter_card`
  and `Sym2.mem_and_mem_iff`): distinct free-degree-≥2 vertices have distinct free-edge sets, so
  residual clauses group cleanly by vertex. This is the paper's §2 "simple-graph remark", which
  the author explicitly flagged as a step they were least sure about.
* **GF(2) parity additivity + the parity-class bijection.** `xorOver_union`, `parity_add`,
  `forbidClause_congr`, `xorOver_congr`, and `parity_forward`/`parity_backward` (a linear
  vertex's surviving residuals are *exactly* the complete parity class `parityCNF` of its
  residual parity).
* **2-core peeling theory** (`TwoCore.lean`): `peelStep` monotonicity, `twoCore_subset_layer`,
  and `unit_vertex_exists` — the engine of Lemma Peel, from the fixpoint definition.
* **Forest leaf existence** (`Forest.lean`): `SimpleGraph.IsAcyclic.exists_degree_one` and its
  Finset form — the engine of the cyclomatic bound.
* **Lemma D, Lemma Peel.** `lemmaD` (affine-residual ⇒ UP+Gauss decides) and `lemmaPeel`
  (under `W ⊆ V(2-core)`, UP assigns every tree edge) are **both fully proved**.
* **Theorem 1 and Corollary 2.** `theorem1` (`sb_gauss ≤ cov`); `cor2_i` (`sb_gauss ≤ d_v−1`);
  `cor2_c_bound` (`sb_gauss ≤ c`, connected `G`); `cor2_ii` (`sb_gauss ≤ min(d_v−1, c)`). All
  fully proved.

## `sorry` status

**None.** `GC_K1` and every dependency are machine-checked with zero `sorry`s (verified by
`lake build` and `#print axioms`). The two pieces that were earlier isolated as the hard
kernels — the 2-core forest structure (for Lemma Peel and the `c`-bound) and the residual
parity-class bijection (for Lemma D) — are now discharged; the forest structure was supplied by
the from-scratch `TwoCore.lean` (peeling) and `Forest.lean` (`IsAcyclic.exists_degree_one`).

### Upstreaming

`TwoCore.lean` and `Forest.lean` are written as general Mathlib-style graph theory and are good
candidates to propose upstream: `SimpleGraph.IsAcyclic.exists_degree_one` (a finite acyclic
graph with an edge has a leaf) is a natural companion to the existing
`IsTree.exists_vert_degree_one_of_nontrivial`, and the 2-core peeling API fills a genuine gap
(Mathlib has no k-core library). They would need the usual upstreaming polish (naming review,
removing the project-specific `degIn`/`peelStep` names in favor of Mathlib conventions, and
generalizing `Fintype`/`DecidableEq` assumptions to `Finite` where possible).

## Faithfulness / modeling notes (auditable)

* **Simple-graph scoping** (as instructed): `V` is a `Fintype`, `G : SimpleGraph V`, edges are
  `Sym2 V`. The paper's parallel-edge caveat only strengthens the upper bound, so dropping it
  loses nothing.
* **Conservative `Decided`.** `Decided` models UP+Gauss returning SAT/CONFLICT by folding in
  UP-conflict and the "all surviving groups are complete parity classes" case, but **omits**
  the extra CONFLICTs that full Gaussian elimination can discover among leftover clauses. This
  is an *under-approximation* of true UP+Gauss-decided. For an **upper bound** on `sbGauss`
  this is the safe direction: fewer decided branches ⇒ fewer backdoors ⇒ a *larger* `sbGauss`,
  so `sbGauss ≤ cov` proved against this model holds a fortiori for exact UP+Gauss. (This also
  means the audit never *over*-claims decidedness.)
* **Residual clauses.** The Gauss extractor groups the *residual* clauses (assigned literals
  substituted out), matching §1.4, not the raw clauses — see `CNF.residualClauses`.
* **Arbitrary `h_v`.** Per the Theorem 1 Remark, the upper bound is insensitive to the vertex
  functions, so we do not require `h_v` non-affine; the result holds for any `h_v`.

Each definition carries a comment tying it to the paper's wording; Lean checks the logic given
these definitions, so the modeling is where to look when auditing faithfulness.
