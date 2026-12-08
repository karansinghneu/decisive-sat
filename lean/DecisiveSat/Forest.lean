import Mathlib

/-!
# Forest leaf existence (reusable, upstreamable)

`SimpleGraph.IsAcyclic.exists_degree_one`: a finite acyclic graph with at least one edge has
a vertex of degree 1 (a leaf). Proof by counting: the forest edge/component identity
(`IsAcyclic.ncard_edgeSet_add_card_connectedComponent`) and the handshake lemma force a
degree-1 vertex — otherwise every connected component would be an isolated vertex, so the
graph would be edgeless. This is the "disconnected-forest leaf" companion to Mathlib's
existing *tree* leaf lemma `IsTree.exists_vert_degree_one_of_nontrivial`.
-/

open Finset SimpleGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- From an isolated vertex (degree 0) every reachable vertex is itself. -/
lemma reachable_eq_of_degree_zero {w x : V} (hw : H.degree w = 0) (hr : H.Reachable w x) :
    w = x := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => have := hadj.degree_pos_left; omega

/-- `H.edgeSet.ncard = #H.edgeFinset`. -/
lemma ncard_edgeSet_eq_card_edgeFinset : H.edgeSet.ncard = #H.edgeFinset := by
  rw [Set.ncard_eq_toFinset_card']
  simp only [SimpleGraph.edgeFinset]

/-- **Forest leaf existence.** A finite acyclic graph with an edge has a degree-1 vertex.
(`hne` is stated on `edgeSet` to avoid an `edgeFinset`-`Fintype`-instance mismatch at call
sites that build `H` as `fromEdgeSet`.) -/
theorem IsAcyclic.exists_degree_one (hac : H.IsAcyclic) (hne : H.edgeSet.Nonempty) :
    ∃ y, H.degree y = 1 := by
  classical
  by_contra hcon
  push_neg at hcon                 -- `hcon : ∀ y, H.degree y ≠ 1`
  -- an edge gives an adjacent pair, so a vertex `a` of positive degree
  obtain ⟨e, he⟩ := hne
  obtain ⟨⟨a, b⟩, rfl⟩ := e.exists_rep
  rw [mem_edgeSet] at he            -- `he : H.Adj a b`
  have hdeg_a : H.degree a ≠ 0 := by have := he.degree_pos_left; omega
  set z := #(univ.filter (fun v => H.degree v = 0)) with hz
  set cc := Fintype.card H.ConnectedComponent with hcc
  set n := Fintype.card V with hn
  -- forest identity `#edges + #components = #vertices`
  have hforest : #H.edgeFinset + cc = n := by
    have h := hac.ncard_edgeSet_add_card_connectedComponent
    rw [ncard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact h
  -- (A): `cc ≤ z`
  have hA : cc ≤ z := by
    have hD : z + #(univ.filter (fun v => ¬ H.degree v = 0)) = n := by
      rw [hz, hn, ← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (s := univ) (fun v => H.degree v = 0)
    have hge : 2 * #(univ.filter (fun v => ¬ H.degree v = 0)) ≤ 2 * #H.edgeFinset := by
      rw [← H.sum_degrees_eq_twice_card_edges]
      have h3 : 2 * #(univ.filter (fun v => ¬ H.degree v = 0))
              = ∑ _v ∈ univ.filter (fun v => ¬ H.degree v = 0), (2 : ℕ) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h1 : ∑ _v ∈ univ.filter (fun v => ¬ H.degree v = 0), (2 : ℕ)
              ≤ ∑ v ∈ univ.filter (fun v => ¬ H.degree v = 0), H.degree v := by
        apply Finset.sum_le_sum
        intro v hv; rw [mem_filter] at hv; have := hcon v; omega
      have h2 : ∑ v ∈ univ.filter (fun v => ¬ H.degree v = 0), H.degree v ≤ ∑ v, H.degree v := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _; exact Nat.zero_le _
      rw [h3]; exact le_trans h1 h2
    omega
  -- (B): `z + 1 ≤ cc`
  have hB : z + 1 ≤ cc := by
    have hinj : Function.Injective
        (fun o : Option {v : V // H.degree v = 0} =>
          o.elim (H.connectedComponentMk a) (fun w => H.connectedComponentMk w.1)) := by
      rintro (_ | ⟨w1, hw1⟩) (_ | ⟨w2, hw2⟩) heq <;> simp only [Option.elim] at heq
      · rfl
      · rw [ConnectedComponent.eq] at heq
        exact absurd (reachable_eq_of_degree_zero hw2 heq.symm ▸ hw2) hdeg_a
      · rw [ConnectedComponent.eq] at heq
        exact absurd (reachable_eq_of_degree_zero hw1 heq ▸ hw1) hdeg_a
      · rw [ConnectedComponent.eq] at heq
        exact congrArg some (Subtype.ext (reachable_eq_of_degree_zero hw1 heq))
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_option, Fintype.card_subtype] at hcard
    rw [← hz, ← hcc] at hcard
    exact hcard
  omega

/-- Finset form of forest-leaf: an acyclic (as `fromEdgeSet`), nonempty, self-loop-free edge
set `FE` has a vertex incident to **exactly one** of its edges. (Bridges `degree` to the
`Finset` incidence count `#(FE.filter (· ∋ y))`, as used by the SAT layer's `freeDeg`.) -/
theorem exists_card_filter_mem_one {FE : Finset (Sym2 V)} (hFE : ∀ e ∈ FE, ¬ e.IsDiag)
    (hac : (fromEdgeSet (↑FE : Set (Sym2 V))).IsAcyclic) (hne : FE.Nonempty) :
    ∃ y, #(FE.filter (fun e => y ∈ e)) = 1 := by
  classical
  letI : DecidableRel (fromEdgeSet (↑FE : Set (Sym2 V))).Adj := Classical.decRel _
  have hedge : (fromEdgeSet (↑FE : Set (Sym2 V))).edgeFinset = FE := by
    ext e
    simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, fun hd => hFE e h ?_⟩⟩
    simpa [Sym2.mem_diagSet] using hd
  have hHne : (fromEdgeSet (↑FE : Set (Sym2 V))).edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := hne
    exact ⟨e, by
      rw [edgeSet_fromEdgeSet]
      exact ⟨he, fun hd => hFE e he (by simpa [Sym2.mem_diagSet] using hd)⟩⟩
  obtain ⟨y, hy⟩ := hac.exists_degree_one hHne
  refine ⟨y, ?_⟩
  rw [← hy, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hedge]

end SimpleGraph
