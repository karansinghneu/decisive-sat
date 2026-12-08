# STATUS — per-item audit verdict

Legend: **DONE** = machine-checked sorry-free (verified by `#print axioms`: only
`propext`/`Classical.choice`/`Quot.sound`). **PARTIAL** = statement faithful and the
reduction to named kernels is machine-checked, but it transitively depends on a `sorry`.
**BLOCKED** = statement faithful, proof carries a `sorry`, with the blocker named.

| Item | Verdict | Where | Notes / blocker |
|------|---------|-------|-----------------|
| **Layer A definitions** (2-core, `d_v`, `c`, `cov`) | **DONE** | `GraphCore.lean` | 2-core built by edge-peeling to a fixpoint; min-degree-≥2 proved; `cov` = `sInf` of cover sizes, shown nonempty. |
| **cov identity** `cov(G,{v}) = d_v − 1` | **DONE** | `GraphCore.cov_singleton` | Sorry-free. Combinatorial half of Corollary 2(i). |
| **Layer B definitions** (CNF, residual, UP, parity classes, `Decided`, `sbGauss`) | **DONE** | `Sat.lean` | All typecheck. `Decided` is a documented conservative under-approximation (safe for an upper bound). |
| **UP soundness + termination** | **DONE** | `Theorems.{UPReaches_extends, exists_UP_fixpoint}` | Sorry-free. |
| **`sbGauss` non-vacuity** (`≤ \|E\|`, nonempty backdoor set) | **DONE** | `Theorems.{decided_of_total, isStrongBackdoor_univ, sbGauss_le_card}` | Sorry-free; rules out `sInf ∅ = 0` vacuity. |
| **Residual-clause analysis** (§1.4 primitives) | **DONE** | `ResidualAnalysis.{freeLits_forbidClause, card_freeLits_forbidClause}` | Sorry-free. |
| **2-core peeling theory** (monotonicity, layers, extremal `unit_vertex_exists`) | **DONE** | `TwoCore.lean` | Sorry-free, self-contained, upstreamable. Replaces the paper's hanging-forest decomposition with an equivalent peeling statement proved from the fixpoint definition — **no cycle/walk machinery**. |
| **Forest leaf existence** (`SimpleGraph.IsAcyclic.exists_degree_one`) | **DONE** | `Forest.lean` | Sorry-free, upstreamable. A finite acyclic graph with an edge has a degree-1 vertex (via the forest edge/component identity + handshake). The disconnected-forest companion to Mathlib's `IsTree.exists_vert_degree_one_of_nontrivial`, plus a `degree`↔`Finset`-incidence bridge `exists_card_filter_mem_one`. |
| **Lemma D, steps 1–3** (surviving ⇒ free degree ≥ 2) | **DONE** | `ResidualAnalysis.freeDeg_ge_two_of_surviving` | Sorry-free. The paper's qualitative crux. |
| **Lemma D, step 4** (simple-graph distinctness of free-edge sets) | **DONE** | `ResidualAnalysis.freeInc_distinct` | Sorry-free. The paper's §2 "simple-graph remark", flagged by the author as least sure. |
| **Lemma D, step 5** (residual parity-class bijection) | **DONE** | `ResidualAnalysis.{parity_forward, parity_backward, xorOver_union, …}` | Sorry-free GF(2)/`Finset`-image computation. |
| **Lemma D** (affine-residual ⇒ decided) | **DONE** | `Theorems.lemmaD` | **Fully sorry-free** (standard axioms only). |
| **Lemma Peel** (linear hanging trees peel) | **DONE** | `Theorems.lemmaPeel` (via `TwoCore.unit_vertex_exists`, `ResidualAnalysis.hasUnit_of_linear_freeDeg_one`) | **Fully sorry-free.** A free tree edge exposes a non-core (hence linear) free-degree-1 vertex, which forces — contradicting the fixpoint. |
| **Theorem 1** `W ⊆ V(2-core) ⇒ sb_gauss ≤ cov` | **DONE** | `Theorems.theorem1` | **Fully sorry-free** (standard axioms only). The main deliverable. |
| **Corollary 2(i)** `sb_gauss ≤ d_v − 1` | **DONE** | `Theorems.cor2_i` | **Fully sorry-free** (from `theorem1` + `cov_singleton`). |
| **Corollary 2(ii)** `sb_gauss ≤ min(d_v − 1, c)` (connected `G`) | **DONE** | `Theorems.{cor2_c_bound, cor2_ii}` | **Fully sorry-free.** `cor2_c_bound`: a feedback edge set `S = E ∖ T` (`T` a spanning tree, `|S| = c`) is a strong backdoor — the free edges after UP form a subforest of `T`, so by `Forest.exists_card_filter_mem_one` a free-degree-1 vertex exists; it is either `v` (so `freeDeg v = 1`) or linear (so UP fires), either way `freeDeg v ≤ 1` and `lemmaD` decides. Connectedness is a hypothesis (needed for `c` = feedback-set size). |

## Summary

* **GC_K1 is fully machine-checked, 0 `sorry`s, top to bottom.** Confirmed by `lake build`
  (no `sorry`) and `#print axioms`: `theorem1`, `cor2_i`, `cor2_ii`, `cor2_c_bound`, `lemmaD`,
  `lemmaPeel` (and the reusable `TwoCore`/`Forest` lemmas) depend only on
  `propext` / `Classical.choice` / `Quot.sound`.
* **No mathematical error found** in the paper's argument. Two structural prerequisites that
  Mathlib lacked were built from scratch and are self-contained / upstreamable: the 2-core
  **peeling theory** (`TwoCore.lean`, engine of Lemma Peel) and **forest leaf existence**
  (`Forest.lean`, `SimpleGraph.IsAcyclic.exists_degree_one`, used for the cyclomatic bound).
