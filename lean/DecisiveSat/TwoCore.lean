import DecisiveSat.GraphCore

/-!
# 2-core structural theory via peeling layers

Self-contained, upstreamable graph theory for the 2-core defined by edge-peeling
(`GraphCore.twoCoreEdges`). The key result is `unit_vertex_exists`: any edge set that
contains an edge outside the 2-core has a vertex of degree exactly 1 that lies outside the
2-core. This is proved by an **extremal argument on the peeling layers** — the edge peeled
earliest among the candidate edges exposes such a vertex — avoiding any cycle/walk
machinery. It is the engine behind Lemma Peel (hanging trees peel completely).

Paper correspondence: this replaces the paper's "`E ∖ C` is a forest; a hanging tree has a
non-root leaf" (§1.2 / §3.1) with an equivalent peeling statement that is directly
formalizable from the fixpoint definition of the 2-core.
-/

open Finset Function

namespace DecisiveSat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `degIn` is monotone in the edge set. -/
lemma degIn_mono {S S' : Finset (Sym2 V)} (h : S ⊆ S') (v : V) : degIn S v ≤ degIn S' v :=
  card_le_card (filter_subset_filter _ h)

/-- `peelStep` is monotone (since `degIn` is). -/
lemma peelStep_mono {S S' : Finset (Sym2 V)} (h : S ⊆ S') : peelStep S ⊆ peelStep S' := by
  intro e he
  rw [peelStep, mem_filter] at he ⊢
  exact ⟨h he.1, fun v hv => le_trans (he.2 v hv) (degIn_mono h v)⟩

/-- Iterates of `peelStep` are monotone. -/
lemma iterate_peelStep_mono (k : ℕ) {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    peelStep^[k] A ⊆ peelStep^[k] B := by
  induction k generalizing A B with
  | zero => simpa using h
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact peelStep_mono (ih h)

/-- A fixed point of `peelStep` stays fixed under any number of iterations. -/
lemma peelStep_iterate_fixed_of_fixed {S : Finset (Sym2 V)} (h : peelStep S = S) :
    ∀ k, peelStep^[k] S = S
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', peelStep_iterate_fixed_of_fixed h k, h]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The 2-core lies inside every peeling layer. -/
lemma twoCore_subset_layer (k : ℕ) : twoCoreEdges G ⊆ peelStep^[k] G.edgeFinset := by
  have h1 : peelStep^[k] (twoCoreEdges G) ⊆ peelStep^[k] G.edgeFinset :=
    iterate_peelStep_mono k (twoCoreEdges_subset G)
  rwa [peelStep_iterate_fixed_of_fixed (peelStep_twoCoreEdges G) k] at h1

/-- Auxiliary induction (on the number of peel steps) for `unit_vertex_exists`. -/
lemma unit_vertex_aux (FE : Finset (Sym2 V)) (hFE : FE ⊆ G.edgeFinset) :
    ∀ k, (∃ e ∈ FE, e ∉ peelStep^[k] G.edgeFinset) →
      ∃ y, ¬ inTwoCore G y ∧ degIn FE y = 1 := by
  intro k
  induction k with
  | zero =>
      rintro ⟨e, heFE, henot⟩
      exact absurd (hFE heFE) (by simpa using henot)
  | succ k ih =>
      rintro ⟨e, heFE, henot⟩
      by_cases hprev : ∃ e' ∈ FE, e' ∉ peelStep^[k] G.edgeFinset
      · exact ih hprev
      · push_neg at hprev        -- `hprev : ∀ e' ∈ FE, e' ∈ peelStep^[k] G.edgeFinset`
        have heLayerK : e ∈ peelStep^[k] G.edgeFinset := hprev e heFE
        have heNotPeel : e ∉ peelStep (peelStep^[k] G.edgeFinset) := by
          rw [Function.iterate_succ_apply'] at henot; exact henot
        -- an endpoint `y` of `e` has layer-degree ≤ 1
        have hex : ∃ y ∈ e, degIn (peelStep^[k] G.edgeFinset) y ≤ 1 := by
          by_contra hcon
          push_neg at hcon
          exact heNotPeel (by
            rw [peelStep, mem_filter]
            exact ⟨heLayerK, fun v hv => by have := hcon v hv; omega⟩)
        obtain ⟨y, hye, hydeg⟩ := hex
        -- `y`'s unique layer-k edge is `e`
        have hle : ((peelStep^[k] G.edgeFinset).filter (fun e' => y ∈ e')).card ≤ 1 := hydeg
        have hge : 1 ≤ ((peelStep^[k] G.edgeFinset).filter (fun e' => y ∈ e')).card :=
          card_pos.mpr ⟨e, by rw [mem_filter]; exact ⟨heLayerK, hye⟩⟩
        obtain ⟨a, ha⟩ := card_eq_one.mp (le_antisymm hle hge)
        have hea : (peelStep^[k] G.edgeFinset).filter (fun e' => y ∈ e') = {e} := by
          have hmem : e ∈ (peelStep^[k] G.edgeFinset).filter (fun e' => y ∈ e') := by
            rw [mem_filter]; exact ⟨heLayerK, hye⟩
          rw [ha, mem_singleton] at hmem
          rw [ha, hmem]
        refine ⟨y, ?_, ?_⟩
        · -- `y` is outside the 2-core (its only layer-k edge `e` is not a core edge)
          rintro ⟨ec, hec, hyec⟩
          have : ec ∈ (peelStep^[k] G.edgeFinset).filter (fun e' => y ∈ e') := by
            rw [mem_filter]; exact ⟨twoCore_subset_layer G k hec, hyec⟩
          rw [hea, mem_singleton] at this
          subst this
          exact heNotPeel (by
            have hcl := twoCore_subset_layer G (k + 1) hec
            rwa [Function.iterate_succ_apply'] at hcl)
        · -- every FE-edge at `y` lies in layer k (by `hprev`), hence equals `e`
          have hFEfilter : FE.filter (fun e' => y ∈ e') = {e} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨by rw [mem_filter]; exact ⟨heFE, hye⟩, ?_⟩
            intro e'' he''
            rw [mem_filter] at he''
            have : e'' ∈ (peelStep^[k] G.edgeFinset).filter (fun e' => y ∈ e') := by
              rw [mem_filter]; exact ⟨hprev e'' he''.1, he''.2⟩
            rw [hea, mem_singleton] at this
            exact this
          show (FE.filter (fun e' => y ∈ e')).card = 1
          rw [hFEfilter, card_singleton]

/-- **The peeling engine (Lemma Peel's core).** If an edge set `FE ⊆ E` contains an edge
outside the 2-core, then some vertex outside the 2-core has `FE`-degree exactly 1. -/
lemma unit_vertex_exists (FE : Finset (Sym2 V)) (hFE : FE ⊆ G.edgeFinset)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ FE) (he₀core : e₀ ∉ twoCoreEdges G) :
    ∃ y, ¬ inTwoCore G y ∧ degIn FE y = 1 :=
  unit_vertex_aux G FE hFE G.edgeFinset.card ⟨e₀, he₀, he₀core⟩

end DecisiveSat
