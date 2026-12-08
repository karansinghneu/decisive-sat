import Mathlib

/-!
# Layer A: Combinatorics of the 2-core and the covering number

Formalizes the graph-theoretic layer of the Gauss-cover upper bound
(`GAUSS_COVER_PROOF.md`, §1.2 / §1.4). We work with a finite **simple** graph `G`
on a `Fintype` `V` (simple-graph scoping, as instructed: no self-loops, no parallel
edges).

Paper correspondence (each definition is annotated with the paper wording it models):

* `twoCoreEdges G` : the edge set `C` of the 2-core (§1.2), built by iterated peeling
  of edges that have an endpoint of current degree `< 2`.
* `twoCoreDeg G v` : the 2-core degree `d_v` (§1.2) = number of core edges at `v`.
* `cyclomatic G`   : `c = |E| − |V| + 1` (§1.4).
* `IsCover`, `cov` : the 2-core covering number (§1.2, Definition).

Headline **sorry-free** result: `cov_singleton`, i.e. `cov(G,{v}) = d_v − 1` for a
2-core vertex `v` (the combinatorial half of Corollary 2(i)).
-/

open Finset Function

namespace DecisiveSat

/-! ### Generic finset-iteration helpers (monovariant for a shrinking map) -/

variable {β : Type*}

/-- Iterating a map that only shrinks finsets keeps the result inside the start. -/
lemma iterate_subset (f : Finset β → Finset β) (hf : ∀ S, f S ⊆ S) :
    ∀ (n : ℕ) (S : Finset β), f^[n] S ⊆ S
  | 0, S => by simp
  | n + 1, S => by
      rw [Function.iterate_succ_apply]
      exact (iterate_subset f hf n (f S)).trans (hf S)

/-- Monovariant: after `n` steps either we reached a fixed point, or the cardinality
dropped by at least `n`. -/
lemma iterate_card_or_fixed (f : Finset β → Finset β) (hf : ∀ S, f S ⊆ S) (S : Finset β) :
    ∀ n, IsFixedPt f (f^[n] S) ∨ (f^[n] S).card + n ≤ S.card := by
  intro n
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with hfix | hcard
    · left
      have h1 : f^[n + 1] S = f^[n] S := by rw [Function.iterate_succ_apply']; exact hfix
      show f (f^[n + 1] S) = f^[n + 1] S
      rw [h1]; exact hfix
    · by_cases hfn : IsFixedPt f (f^[n] S)
      · left
        have h1 : f^[n + 1] S = f^[n] S := by rw [Function.iterate_succ_apply']; exact hfn
        show f (f^[n + 1] S) = f^[n + 1] S
        rw [h1]; exact hfn
      · right
        have hne : f (f^[n] S) ≠ f^[n] S := hfn
        have hss : f (f^[n] S) ⊂ f^[n] S := lt_of_le_of_ne (hf _) hne
        have hlt : (f (f^[n] S)).card < (f^[n] S).card := card_lt_card hss
        have hgoal : (f^[n + 1] S).card = (f (f^[n] S)).card := by
          rw [Function.iterate_succ_apply']
        rw [hgoal]; omega

/-- A shrinking map reaches a fixed point within `|S|` iterations. -/
lemma exists_fixed (f : Finset β → Finset β) (hf : ∀ S, f S ⊆ S) (S : Finset β) :
    f (f^[S.card] S) = f^[S.card] S := by
  rcases iterate_card_or_fixed f hf S S.card with hfix | hcard
  · exact hfix
  · have h0 : (f^[S.card] S).card = 0 := by omega
    have hempty : f^[S.card] S = ∅ := card_eq_zero.mp h0
    rw [hempty]
    exact subset_empty.mp (hf ∅)

/-! ### The graph, its 2-core, degree, cyclomatic number -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree of `v` inside an edge set `S`: the number of edges of `S` incident to `v`.
Models the "free/current degree" bookkeeping of §1.4. -/
def degIn (S : Finset (Sym2 V)) (v : V) : ℕ := (S.filter (fun e => v ∈ e)).card

/-- One peeling step (§1.2): keep an edge iff **both** endpoints currently have degree
`≥ 2`. Iterating this to a fixpoint deletes every vertex of degree `≤ 1`, which is the
definition of the 2-core. -/
def peelStep (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  S.filter (fun e => ∀ v ∈ e, 2 ≤ degIn S v)

lemma peelStep_subset (S : Finset (Sym2 V)) : peelStep S ⊆ S := filter_subset _ _

/-- The edge set `C` of the 2-core (§1.2): peel `|E|` times from the full edge set,
which is enough to reach the fixpoint (`exists_fixed`). -/
def twoCoreEdges : Finset (Sym2 V) :=
  peelStep^[G.edgeFinset.card] G.edgeFinset

lemma twoCoreEdges_subset : twoCoreEdges G ⊆ G.edgeFinset :=
  iterate_subset peelStep peelStep_subset _ _

/-- The 2-core edge set is a fixed point of peeling: every one of its edges has both
endpoints of degree `≥ 2` **within the 2-core**. This is the minimum-degree-`≥ 2`
property of §1.2. -/
lemma peelStep_twoCoreEdges : peelStep (twoCoreEdges G) = twoCoreEdges G :=
  exists_fixed peelStep peelStep_subset _

/-- Minimum degree `≥ 2` inside the 2-core (§1.2, first bullet). -/
lemma twoCore_min_deg {v : V} {e : Sym2 V} (he : e ∈ twoCoreEdges G) (hve : v ∈ e) :
    2 ≤ degIn (twoCoreEdges G) v := by
  have hfix := peelStep_twoCoreEdges G
  rw [← hfix] at he
  rw [peelStep, mem_filter] at he
  exact he.2 v hve

/-- The 2-core degree `d_v` (§1.2): number of 2-core edges incident to `v`. For a
2-core vertex this is `≥ 2`; for a tree vertex it is `0`. -/
def twoCoreDeg (v : V) : ℕ := degIn (twoCoreEdges G) v

/-- Incident 2-core edges of `v`. Its cardinality is `twoCoreDeg G v` by definition. -/
def coreInc (v : V) : Finset (Sym2 V) := (twoCoreEdges G).filter (fun e => v ∈ e)

lemma coreInc_card (v : V) : (coreInc G v).card = twoCoreDeg G v := rfl

lemma coreInc_subset (v : V) : coreInc G v ⊆ twoCoreEdges G := filter_subset _ _

/-- A vertex lies in the 2-core iff it is an endpoint of some 2-core edge (equivalently
`d_v ≥ 1`, equivalently `d_v ≥ 2` by `twoCore_min_deg`). -/
def inTwoCore (v : V) : Prop := ∃ e ∈ twoCoreEdges G, v ∈ e

lemma inTwoCore_iff_deg_pos (v : V) : inTwoCore G v ↔ 1 ≤ twoCoreDeg G v := by
  unfold inTwoCore twoCoreDeg degIn
  rw [Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, filter_eq_empty_iff]
  simp only [not_forall, not_not]
  constructor
  · rintro ⟨e, he, hve⟩; exact ⟨e, he, hve⟩
  · rintro ⟨e, he, hve⟩; exact ⟨e, he, hve⟩

/-- 2-core vertices have 2-core degree `≥ 2`. -/
lemma inTwoCore_deg_ge_two (v : V) (h : inTwoCore G v) : 2 ≤ twoCoreDeg G v := by
  obtain ⟨e, he, hve⟩ := h
  exact twoCore_min_deg G he hve

/-- Cyclomatic number `c = |E| − |V| + 1` (§1.4). Kept over `ℤ` so the definition is
total; for connected `G` it is `≥ 0`. -/
def cyclomatic : ℤ := (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 1

/-! ### The 2-core covering number `cov(G,W)` (§1.2 Definition) -/

/-- `S` is a cover for `W` (§1.2): `S ⊆ C`, and every `v ∈ W` has at most one incident
2-core edge left outside `S`. -/
def IsCover (W : Finset V) (S : Finset (Sym2 V)) : Prop :=
  S ⊆ twoCoreEdges G ∧ ∀ v ∈ W, ((coreInc G v) \ S).card ≤ 1

/-- The full 2-core edge set is always a cover, so the set of cover sizes is nonempty. -/
lemma isCover_twoCoreEdges (W : Finset V) : IsCover G W (twoCoreEdges G) := by
  refine ⟨subset_rfl, fun v _ => ?_⟩
  have : coreInc G v \ twoCoreEdges G = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (coreInc_subset G v)
  rw [this]; simp

/-- The 2-core covering number `cov(G,W)` (§1.2): the minimum size of a cover. -/
noncomputable def cov (W : Finset V) : ℕ :=
  sInf {n | ∃ S, IsCover G W S ∧ S.card = n}

lemma cov_mem (W : Finset V) : cov G W ∈ {n | ∃ S, IsCover G W S ∧ S.card = n} := by
  apply Nat.sInf_mem
  exact ⟨(twoCoreEdges G).card, twoCoreEdges G, isCover_twoCoreEdges G W, rfl⟩

/-- `cov` is a lower bound: any cover has size `≥ cov`. -/
lemma cov_le_of_isCover {W : Finset V} {S : Finset (Sym2 V)} (h : IsCover G W S) :
    cov G W ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

/-! ### The covering identity `cov(G,{v}) = d_v − 1` (Corollary 2(i)) -/

/-- **Corollary 2(i), combinatorial half.** For a vertex of positive 2-core degree,
`cov(G,{v}) = d_v − 1`. (For a 2-core vertex `d_v ≥ 2`; the proof only needs `d_v ≥ 1`.)

Intent (paper §5): with a single nonlinear vertex, the covering requirement is exactly
"delete `≥ d_v − 1` of `v`'s `d_v` incident 2-core edges", whose minimum is `d_v − 1`. -/
theorem cov_singleton (v : V) (hv : 1 ≤ twoCoreDeg G v) :
    cov G ({v} : Finset V) = twoCoreDeg G v - 1 := by
  have hcard : (coreInc G v).card = twoCoreDeg G v := coreInc_card G v
  -- A set `S` covers `{v}` iff `S ⊆ C` and `(coreInc v \ S).card ≤ 1`.
  have cover_iff : ∀ S, IsCover G {v} S ↔ (S ⊆ twoCoreEdges G ∧ (coreInc G v \ S).card ≤ 1) := by
    intro S
    unfold IsCover
    simp only [mem_singleton, forall_eq]
  apply le_antisymm
  · -- Upper bound: exhibit a cover of size `d − 1`.
    obtain ⟨S₀, hS₀sub, hS₀card⟩ :=
      Finset.exists_subset_card_eq (s := coreInc G v) (n := twoCoreDeg G v - 1) (by rw [hcard]; omega)
    have hcov : IsCover G {v} S₀ := by
      rw [cover_iff]
      refine ⟨hS₀sub.trans (coreInc_subset G v), ?_⟩
      have hsd₀ : (coreInc G v \ S₀).card = (coreInc G v).card - S₀.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₀sub]
      rw [hsd₀, hcard, hS₀card]
      omega
    calc cov G {v} ≤ S₀.card := cov_le_of_isCover G hcov
      _ = twoCoreDeg G v - 1 := hS₀card
  · -- Lower bound: every cover has size `≥ d − 1`.
    obtain ⟨S, hScov, hScard⟩ := cov_mem G {v}
    rw [cover_iff] at hScov
    obtain ⟨_, hsd⟩ := hScov
    -- `|coreInc v ∩ S| + |coreInc v \ S| = |coreInc v| = d`, and `|coreInc v ∩ S| ≤ |S|`.
    have h1 : (coreInc G v ∩ S).card + (coreInc G v \ S).card = twoCoreDeg G v := by
      rw [Finset.card_inter_add_card_sdiff, hcard]
    have hle : (coreInc G v ∩ S).card ≤ S.card := card_le_card inter_subset_right
    -- From `d − k ≤ 1` and `k ≤ d` get `d − 1 ≤ k ≤ |S| = cov`.
    rw [← hScard]
    omega

end DecisiveSat
