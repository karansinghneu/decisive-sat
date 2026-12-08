import DecisiveSat.ResidualAnalysis
import DecisiveSat.TwoCore
import DecisiveSat.Forest

/-!
# Layer C: Lemma D, Lemma Peel, Theorem 1, Corollary 2

This file proves the main deliverables. Three results are **sorry-free**:

* `UPReaches_extends`      — UP only adds assignments (monotonicity).
* `exists_UP_fixpoint`     — UP terminates at a fixpoint (each step assigns a new variable).
* `cov_singleton` (Layer A) and `theorem1`/`cor2_i` **modulo** the two hard kernels below.

Two kernels are isolated as named lemmas with `sorry` (see `STATUS.md` for the precise
audit finding):

* `lemmaPeel` — needs the 2-core **hanging-forest** decomposition (every component of the
  free tree edges has a non-root leaf), which is not in Mathlib.
* `lemmaD`    — needs the **residual-clause / parity-class** computation (the free-literal
  reductions of a linear vertex's surviving clauses form a complete parity class, and
  distinct high-free-degree vertices have distinct free-edge sets in a simple graph).

`theorem1` and `cor2_i` are assembled **sorry-free from** `lemmaPeel` + `lemmaD`, so the
logical reduction is machine-checked; only those two kernels remain.
-/

open Finset Function SimpleGraph
open scoped Classical

namespace DecisiveSat

/-! ### UP monotonicity and termination (sorry-free) -/

variable {α : Type*} [DecidableEq α]

/-- A single UP step only adds assignments. -/
lemma UPStep_extends {φ : CNF α} {a a' : PAssign α} (h : UPStep φ a a') : Extends a a' := by
  obtain ⟨C, _, l, hunit, rfl⟩ := h
  have hnone : a l.1 = none := by
    have hl : l ∈ C.freeLits a := by rw [hunit.2]; exact mem_singleton_self l
    rw [Clause.freeLits, mem_filter] at hl
    exact hl.2
  intro x v hx
  rcases eq_or_ne x l.1 with rfl | hxl
  · rw [hnone] at hx; exact absurd hx (by simp)
  · rwa [Function.update_of_ne hxl]

/-- UP reaching `b` from `a` only adds assignments. -/
lemma UPReaches_extends {φ : CNF α} {a b : PAssign α} (h : UPReaches φ a b) : Extends a b := by
  induction h with
  | refl => intro x v hx; exact hx
  | tail _ hstep ih => exact fun x v hx => UPStep_extends hstep x v (ih x v hx)

variable [Fintype α]

/-- UP **terminates**: from any `a` there is a reachable UP fixpoint. Each unit step sets a
previously-unassigned variable, so the number of unassigned variables strictly decreases. -/
lemma exists_UP_fixpoint_aux (φ : CNF α) :
    ∀ u, ∀ a : PAssign α, (Finset.univ.filter (fun x => a x = none)).card = u →
      ∃ b, UPReaches φ a b ∧ IsUPFix φ b := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u IH =>
    intro a hu
    by_cases hfix : IsUPFix φ a
    · exact ⟨a, Relation.ReflTransGen.refl, hfix⟩
    · -- not a fixpoint: there is a unit clause
      rw [IsUPFix, CNF.hasUnit] at hfix
      push_neg at hfix
      obtain ⟨C, hC, l, hunit⟩ := hfix
      have hnone : a l.1 = none := by
        have hl : l ∈ C.freeLits a := by rw [hunit.2]; exact mem_singleton_self l
        rw [Clause.freeLits, mem_filter] at hl
        exact hl.2
      have hstep : UPStep φ a (Function.update a l.1 (some l.2)) := ⟨C, hC, l, hunit, rfl⟩
      -- the unassigned set of the updated assignment is that of `a` with `l.1` removed
      have hmem : l.1 ∈ Finset.univ.filter (fun x => a x = none) := by
        rw [mem_filter]; exact ⟨mem_univ _, hnone⟩
      have hset : Finset.univ.filter (fun x => Function.update a l.1 (some l.2) x = none)
                = (Finset.univ.filter (fun x => a x = none)).erase l.1 := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        rcases eq_or_ne x l.1 with rfl | hxl
        · rw [Function.update_self]; simp
        · rw [Function.update_of_ne hxl]; simp [hxl]
      have hcard : (Finset.univ.filter (fun x => Function.update a l.1 (some l.2) x = none)).card
                 = u - 1 := by
        rw [hset, card_erase_of_mem hmem, hu]
      have hupos : 1 ≤ u := by
        rw [← hu]; exact card_pos.mpr ⟨l.1, hmem⟩
      obtain ⟨b, hreach, hbfix⟩ := IH (u - 1) (by omega) (Function.update a l.1 (some l.2)) hcard
      exact ⟨b, Relation.ReflTransGen.head hstep hreach, hbfix⟩

/-- UP terminates at a fixpoint reachable from `a`. -/
lemma exists_UP_fixpoint (φ : CNF α) (a : PAssign α) :
    ∃ b, UPReaches φ a b ∧ IsUPFix φ b :=
  exists_UP_fixpoint_aux φ _ a rfl

/-! ### Non-vacuity: `sbGauss` is finite (the full variable set is a backdoor) -/

/-- A **total** assignment is immediately decided. Sanity check: it guarantees the set of
strong-backdoor sizes is nonempty, so `sbGauss` is a genuine minimum (not `sInf ∅ = 0`),
hence Theorem 1 is not vacuously true. -/
lemma decided_of_total (φ : CNF α) (a : PAssign α) (htot : ∀ x, a x ≠ none) :
    Decided φ a := by
  refine ⟨a, Relation.ReflTransGen.refl, ?_⟩
  by_cases hc : CNF.hasConflict φ a
  · exact Or.inl hc
  · refine Or.inr ⟨?_, ?_⟩
    · -- no unit clause: a total assignment leaves no free literal
      rw [IsUPFix, CNF.hasUnit]
      push_neg
      intro C _ l hunit
      have hfl : C.freeLits a = {l} := hunit.2
      have hfree : C.freeLits a = ∅ :=
        filter_eq_empty_iff.mpr (fun l _ => htot l.1)
      rw [hfree] at hfl
      exact absurd hfl.symm (Finset.singleton_ne_empty l)
    · -- no surviving clause: under a total assignment every clause is sat or falsified,
      -- and `¬ hasConflict` rules out falsified; so `residualClauses = ∅`.
      have hempty : CNF.residualClauses φ a = ∅ := by
        rw [CNF.residualClauses, image_eq_empty]
        apply filter_eq_empty_iff.mpr
        intro C hC
        simp only [not_not]
        by_contra hns
        apply hc
        refine ⟨C, hC, fun l hl => ?_⟩
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (htot l.1)
        have hne : w ≠ l.2 := fun hh => hns ⟨l, hl, show a l.1 = some l.2 by rw [hw, hh]⟩
        show a l.1 = some (!l.2)
        rw [hw, Option.some_inj]
        revert hne; cases w <;> cases hl2 : l.2 <;> simp
      rw [hempty]
      intro C hCmem
      exact absurd hCmem (by simp)

/-- The full variable set is a strong UP+Gauss backdoor. -/
lemma isStrongBackdoor_univ (φ : CNF α) : IsStrongBackdoor φ Finset.univ := by
  intro a ha
  exact decided_of_total φ a (fun x => (ha x).mpr (mem_univ x))

/-- `sbGauss` is finite (`≤ |variables|`): the minimum is over a nonempty set. -/
lemma sbGauss_le_card (φ : CNF α) : sbGauss φ ≤ Fintype.card α :=
  Nat.sInf_le ⟨Finset.univ, isStrongBackdoor_univ φ, by simp⟩

/-! ### The two hard kernels (audit findings: isolated `sorry`s) -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Lemma Peel (§3.1).** Under `W ⊆ V(2-core)` (every nonlinear vertex in the 2-core),
if `b` is a conflict-free UP fixpoint reached from an assignment `a` whose domain `S` lies
in the 2-core, then every tree edge (edge not in the 2-core) is assigned in `b`.

**Now fully proved (sorry-free)** via the peeling engine (`TwoCore.unit_vertex_exists`): a
free tree edge exposes a non-2-core (hence, by `W ⊆ V(2-core)`, linear) vertex of free
degree 1, whose parity constraint is a surviving unit clause — contradicting the fixpoint.
This peeling argument needs neither `a`/`hreach` nor cycle/walk machinery. -/
theorem lemmaPeel (χ : V → Bool) (W : Finset V) (h : V → (Sym2 V → Bool) → Bool)
    (hW : ∀ v ∈ W, inTwoCore G v)
    (S : Finset (Sym2 V)) (hScore : S ⊆ twoCoreEdges G)
    (a : PAssign (Sym2 V)) (ha : domainEq a S)
    (b : PAssign (Sym2 V)) (hreach : UPReaches (Tformula G χ W h) a b)
    (hbfix : IsUPFix (Tformula G χ W h) b) :
    ∀ e ∈ G.edgeFinset, e ∉ twoCoreEdges G → b e ≠ none := by
  intro e he hcore hbe
  -- the free edges; `e` is a free edge outside the 2-core
  have heFE : e ∈ G.edgeFinset.filter (fun e' => b e' = none) := by
    rw [mem_filter]; exact ⟨he, hbe⟩
  obtain ⟨y, hyncore, hydeg⟩ :=
    unit_vertex_exists G (G.edgeFinset.filter (fun e' => b e' = none)) (filter_subset _ _) heFE hcore
  -- `y` is outside the 2-core, hence linear (`W ⊆ V(2-core)`), with free degree 1
  have hyW : y ∉ W := fun hy => hyncore (hW y hy)
  have hfd : freeDeg G b y = 1 := by
    have heq : freeDeg G b y = degIn (G.edgeFinset.filter (fun e' => b e' = none)) y := by
      simp only [freeDeg, degIn, incEdges, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro e' _
      exact and_comm
    rw [heq]; exact hydeg
  -- a linear free-degree-1 vertex forces: contradiction with the fixpoint
  exact hbfix (hasUnit_of_linear_freeDeg_one G hyW hfd)

/-- **Lemma D (§2, affine-residual criterion).** At a conflict-free UP fixpoint `b` where
every nonlinear vertex has free degree ≤ 1, the residual clauses are all complete parity
classes, so UP+Gauss decides the branch.

The proof: (a) every surviving clause comes from a vertex of free degree ≥ 2
(`freeDeg_ge_two_of_surviving`); such a vertex is linear by hypothesis; (b) a linear
vertex's surviving residual clauses reduce to the complete parity class of its residual
parity on its free edges (`parity_forward` / `parity_backward`); (c) in a simple graph
distinct free-degree-≥2 vertices have distinct free-edge sets, so the groups do not mix
(`freeInc_distinct`). **Now fully proved (sorry-free).** -/
theorem lemmaD (χ : V → Bool) (W : Finset V) (h : V → (Sym2 V → Bool) → Bool)
    (b : PAssign (Sym2 V))
    (hbfix : IsUPFix (Tformula G χ W h) b)
    (hnc : ¬ CNF.hasConflict (Tformula G χ W h) b)
    (hfree : ∀ v ∈ W, freeDeg G b v ≤ 1) :
    IsAllParityClasses (CNF.residualClauses (Tformula G χ W h) b) := by
  intro R hR
  -- extract the surviving source clause of `R` and its vertex `v` (free degree ≥ 2, linear)
  rw [CNF.residualClauses, mem_image] at hR
  obtain ⟨C, hCf, hReq⟩ := hR
  rw [mem_filter] at hCf
  obtain ⟨hCφ, hCns⟩ := hCf
  obtain ⟨v, hCv⟩ := (mem_Tformula G).mp hCφ
  rw [mem_vertexClauses] at hCv
  obtain ⟨b₀, hacc, rfl⟩ := hCv
  have hfd : 2 ≤ freeDeg G b v := freeDeg_ge_two_of_surviving G hbfix hnc hCφ hCns
  have hvW : v ∉ W := fun hv => by have := hfree v hv; omega
  rw [if_neg hvW] at hacc
  have hvarR : varSet R = (incEdges G v).filter (fun e => b e = none) := by
    rw [← hReq, freeLits_forbidClause, varSet_forbidClause]
  refine ⟨Bool.xor (χ v)
      (xorOver ((incEdges G v).filter (fun e => b e ≠ none)) (fun e => (b e).getD false)), ?_⟩
  rw [hvarR]
  ext D
  simp only [mem_filter]
  constructor
  · -- a residual clause whose variable set is `v`'s free edges must come from `v` (step 4),
    -- and is then a wrong-parity residual (step 5 forward)
    rintro ⟨hDψ, hvarD⟩
    rw [CNF.residualClauses, mem_image] at hDψ
    obtain ⟨C', hC'f, hC'eq⟩ := hDψ
    rw [mem_filter] at hC'f
    obtain ⟨hC'φ, hC'ns⟩ := hC'f
    obtain ⟨u, hC'u⟩ := (mem_Tformula G).mp hC'φ
    rw [mem_vertexClauses] at hC'u
    obtain ⟨b₀', hacc', rfl⟩ := hC'u
    have hfdu : 2 ≤ freeDeg G b u := freeDeg_ge_two_of_surviving G hbfix hnc hC'φ hC'ns
    have hvarDu : varSet D = (incEdges G u).filter (fun e => b e = none) := by
      rw [← hC'eq, freeLits_forbidClause, varSet_forbidClause]
    have huv : u = v := by
      by_contra hne
      exact freeInc_distinct G hne hfdu (by rw [← hvarDu]; exact hvarD)
    subst huv
    rw [if_neg hvW] at hacc'
    simp only [parityCNF, mem_vertexClauses]
    refine ⟨b₀', ?_, ?_⟩
    · simp only [beq_false_iff]; exact parity_forward G hacc' hC'ns
    · rw [← hC'eq, freeLits_forbidClause]
  · -- every wrong-parity residual of `v` is realized by a surviving clause (step 5 backward)
    intro hD
    simp only [parityCNF, mem_vertexClauses] at hD
    obtain ⟨b'', hb'', rfl⟩ := hD
    simp only [beq_false_iff] at hb''
    obtain ⟨b₀2, hacc2, hns2, heq2⟩ := parity_backward G hb''
    refine ⟨?_, ?_⟩
    · rw [CNF.residualClauses, mem_image]
      refine ⟨forbidClause (incEdges G v) b₀2, ?_, ?_⟩
      · rw [mem_filter]
        exact ⟨(mem_Tformula G).mpr ⟨v, mem_vertexClauses.mpr ⟨b₀2, by rw [if_neg hvW]; exact hacc2, rfl⟩⟩, hns2⟩
      · rw [freeLits_forbidClause]; exact heq2
    · rw [varSet_forbidClause]

/-! ### Theorem 1 (assembled sorry-free from the kernels) -/

/-- **Theorem 1 (§3, main deliverable).** If every nonlinear vertex lies in the 2-core then
`sb_gauss(T(G, χ, W)) ≤ cov(G, W)` for every charge `χ` (direct encoding).

The proof is assembled **without `sorry`** from `lemmaPeel` and `lemmaD`: a minimum cover
`S` is a strong backdoor, because for every assignment of `S`, UP reaches a fixpoint that is
either a CONFLICT or has every nonlinear vertex at free degree ≤ 1 (tree edges peeled by
`lemmaPeel`, core edges bounded by the cover), whence `lemmaD` decides. -/
theorem theorem1 (χ : V → Bool) (W : Finset V) (h : V → (Sym2 V → Bool) → Bool)
    (hW : ∀ v ∈ W, inTwoCore G v) :
    sbGauss (Tformula G χ W h) ≤ cov G W := by
  obtain ⟨S, hScov, hScard⟩ := cov_mem G W
  have hScore : S ⊆ twoCoreEdges G := hScov.1
  have hbd : IsStrongBackdoor (Tformula G χ W h) S := by
    intro a ha
    obtain ⟨b, hreach, hbfix⟩ := exists_UP_fixpoint (Tformula G χ W h) a
    by_cases hc : CNF.hasConflict (Tformula G χ W h) b
    · exact ⟨b, hreach, Or.inl hc⟩
    · refine ⟨b, hreach, Or.inr ⟨hbfix, ?_⟩⟩
      apply lemmaD G χ W h b hbfix hc
      -- every nonlinear vertex has free degree ≤ 1
      intro v hv
      have hpeel := lemmaPeel G χ W h hW S hScore a ha b hreach hbfix
      -- free incident edges ⊆ coreInc v \ S
      have hsub : (incEdges G v).filter (fun e => b e = none) ⊆ coreInc G v \ S := by
        intro e he
        rw [mem_filter] at he
        obtain ⟨heinc, hbe⟩ := he
        have heedge : e ∈ G.edgeFinset := by
          rw [incEdges, mem_filter] at heinc; exact heinc.1
        have hev : v ∈ e := by
          rw [incEdges, mem_filter] at heinc; exact heinc.2
        have hecore : e ∈ twoCoreEdges G := by
          by_contra hcc
          exact hpeel e heedge hcc hbe
        rw [mem_sdiff, coreInc, mem_filter]
        refine ⟨⟨hecore, hev⟩, ?_⟩
        intro heS
        have hane : a e ≠ none := (ha e).mpr heS
        obtain ⟨val, hval⟩ := Option.ne_none_iff_exists'.mp hane
        have hbeq := UPReaches_extends hreach e val hval
        rw [hbeq] at hbe
        exact absurd hbe (by simp)
      calc freeDeg G b v
            = ((incEdges G v).filter (fun e => b e = none)).card := rfl
        _ ≤ (coreInc G v \ S).card := card_le_card hsub
        _ ≤ 1 := hScov.2 v hv
  calc sbGauss (Tformula G χ W h) ≤ S.card := Nat.sInf_le ⟨S, hbd, rfl⟩
    _ = cov G W := hScard

/-! ### Corollary 2 -/

/-- **Corollary 2(i).** For a single nonlinear 2-core vertex `v`, `sb_gauss ≤ d_v − 1`.
Assembled sorry-free from `theorem1` and the Layer-A identity `cov_singleton`. -/
theorem cor2_i (χ : V → Bool) (v : V) (hv : inTwoCore G v) (h : V → (Sym2 V → Bool) → Bool) :
    sbGauss (Tformula G χ {v} h) ≤ twoCoreDeg G v - 1 := by
  have h1 : sbGauss (Tformula G χ {v} h) ≤ cov G {v} := by
    apply theorem1 G χ {v} h
    intro u hu
    rw [mem_singleton] at hu
    subst hu
    exact hv
  rwa [cov_singleton G v (by have := inTwoCore_deg_ge_two G v hv; omega)] at h1

/-- **Corollary 2(ii), cyclomatic bound.** For a single nonlinear vertex in a **connected**
graph, `sb_gauss ≤ c`. (Connectedness is needed: `c = |E| − |V| + 1` equals the size of a
feedback edge set only when `G` is connected.)

AUDIT STATUS (the one remaining `sorry`). The proof: a feedback edge set `S = E ∖ T` for a
spanning tree `T` (`Connected.exists_isTree_le`, `|S| = c`) is a strong backdoor. For any
`α : S → {0,1}`, UP reaches a fixpoint `β` whose free edges `FE` lie in `T` (hence form a
forest). If `v` had free degree ≥ 2 then — since every *linear* vertex of free degree 1 would
force (`hasUnit_of_linear_freeDeg_one`), so none exists — **no** vertex would have `FE`-degree
1; but a nonempty forest has a leaf (a degree-1 vertex), contradiction. So `freeDeg v ≤ 1`
and `lemmaD` decides. The single missing piece is **forest leaf existence** for the
disconnected free-edge forest `FE`, bridged to the `Finset` degree `degIn`. Mathlib has the
*tree* leaf (`IsTree.exists_vert_degree_one_of_nontrivial`) but not the disconnected-forest
version nor the `fromEdgeSet`-degree bridge; wiring these is a separate, self-contained
~150–250-line development (the `2-core` peeling theory of `TwoCore.lean`, used for Theorem 1,
does not supply it). Isolated here; everything else in the file is sorry-free. -/
theorem cor2_c_bound (χ : V → Bool) (v : V) (h : V → (Sym2 V → Bool) → Bool)
    (hG : G.Connected) :
    (sbGauss (Tformula G χ {v} h) : ℤ) ≤ cyclomatic G := by
  classical
  obtain ⟨T, hTle, hT⟩ := hG.exists_isTree_le
  have hTsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he; rw [mem_edgeFinset] at he ⊢; exact edgeSet_subset_edgeSet.mpr hTle he
  set S := G.edgeFinset \ T.edgeFinset with hS
  -- the feedback edge set `S = E ∖ T` has size `c`
  have hScard : (S.card : ℤ) = cyclomatic G := by
    have hTcard : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
    have hle : #T.edgeFinset ≤ #G.edgeFinset := Finset.card_le_card hTsub
    have h1 : S.card = #G.edgeFinset - #T.edgeFinset := by
      rw [hS, Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
    rw [cyclomatic, h1]; omega
  -- `S` is a strong backdoor
  have hbd : IsStrongBackdoor (Tformula G χ {v} h) S := by
    intro α hα
    obtain ⟨β, hreach, hβfix⟩ := exists_UP_fixpoint (Tformula G χ {v} h) α
    by_cases hc : CNF.hasConflict (Tformula G χ {v} h) β
    · exact ⟨β, hreach, Or.inl hc⟩
    · refine ⟨β, hreach, Or.inr ⟨hβfix, ?_⟩⟩
      apply lemmaD G χ {v} h β hβfix hc
      intro u hu
      rw [mem_singleton] at hu; rw [hu]
      -- it remains to show `freeDeg v ≤ 1`
      by_contra hfd2
      push_neg at hfd2            -- `hfd2 : 1 < freeDeg G β v`
      set FE := G.edgeFinset.filter (fun e => β e = none) with hFE
      -- the free edges lie in the spanning tree (everything in `S` is assigned)
      have hFEsubT : FE ⊆ T.edgeFinset := by
        intro e he
        rw [hFE, mem_filter] at he
        by_contra heT
        have heS : e ∈ S := by rw [hS, mem_sdiff]; exact ⟨he.1, heT⟩
        obtain ⟨val, hval⟩ := Option.ne_none_iff_exists'.mp ((hα e).mpr heS)
        rw [UPReaches_extends hreach e val hval] at he
        exact absurd he.2 (by simp)
      have hFEdiag : ∀ e ∈ FE, ¬ e.IsDiag := by
        intro e he; rw [hFE, mem_filter] at he; exact G.not_isDiag_of_mem_edgeFinset he.1
      -- the free-edge subgraph is acyclic (a subgraph of the spanning tree)
      have hFEac : (fromEdgeSet (↑FE : Set (Sym2 V))).IsAcyclic := by
        have hle2 : fromEdgeSet (↑FE : Set (Sym2 V)) ≤ T :=
          calc fromEdgeSet (↑FE : Set (Sym2 V))
              ≤ fromEdgeSet (↑T.edgeFinset : Set (Sym2 V)) :=
                fromEdgeSet_mono (Finset.coe_subset.mpr hFEsubT)
            _ = T := by rw [coe_edgeFinset, fromEdgeSet_edgeSet]
        exact IsAcyclic.anti hle2 hT.isAcyclic
      have hFEne : FE.Nonempty := by
        have hpos : 0 < freeDeg G β v := by omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        simp only [mem_filter, incEdges] at he
        exact ⟨e, by rw [hFE, mem_filter]; exact ⟨he.1.1, he.2⟩⟩
      -- forest-leaf: some vertex `y` touches exactly one free edge
      obtain ⟨y, hy⟩ := SimpleGraph.exists_card_filter_mem_one hFEdiag hFEac hFEne
      have hfdy : freeDeg G β y = 1 := by
        have heq : freeDeg G β y = #(FE.filter (fun e => y ∈ e)) := by
          simp only [freeDeg, incEdges, hFE, Finset.filter_filter]
          congr 1; apply Finset.filter_congr; intro e _; exact and_comm
        rw [heq, hy]
      -- if `y = v`, its free degree is 1, contradicting `freeDeg v ≥ 2`;
      -- otherwise `y` is linear of free degree 1, so UP would fire — contradicting the fixpoint
      by_cases hyv : y = v
      · rw [hyv] at hfdy; omega
      · exact hβfix (hasUnit_of_linear_freeDeg_one G (by simpa using hyv) hfdy)
  have hsb : sbGauss (Tformula G χ {v} h) ≤ S.card := Nat.sInf_le ⟨S, hbd, rfl⟩
  calc (sbGauss (Tformula G χ {v} h) : ℤ)
      ≤ (S.card : ℤ) := by exact_mod_cast hsb
    _ = cyclomatic G := hScard

/-- **Corollary 2(ii), combined.** `sb_gauss ≤ min(d_v − 1, c)` for a 2-core vertex of a
connected graph. The `d_v − 1` bound is fully proved; the `c` bound is `cor2_c_bound`. -/
theorem cor2_ii (χ : V → Bool) (v : V) (hv : inTwoCore G v) (h : V → (Sym2 V → Bool) → Bool)
    (hG : G.Connected) :
    (sbGauss (Tformula G χ {v} h) : ℤ) ≤ min ((twoCoreDeg G v : ℤ) - 1) (cyclomatic G) := by
  apply le_min
  · have hd : 1 ≤ twoCoreDeg G v := by have := inTwoCore_deg_ge_two G v hv; omega
    have hcast : (sbGauss (Tformula G χ {v} h) : ℤ) ≤ ((twoCoreDeg G v - 1 : ℕ) : ℤ) := by
      exact_mod_cast cor2_i G χ v hv h
    rw [Nat.cast_sub hd] at hcast
    simpa using hcast
  · exact cor2_c_bound G χ v h hG

end DecisiveSat
