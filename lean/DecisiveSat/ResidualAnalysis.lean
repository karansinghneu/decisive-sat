import DecisiveSat.Formula

/-!
# Residual-clause analysis primitives (§1.4) and simple-graph distinctness

These are the sorry-free computational facts underlying Lemma D.  They machine-check the
paper's "residual-clause analysis" (§1.4): substituting the assigned incident edges turns a
vertex's forbid-clause into the forbid-clause on its **free** incident edges.
-/

open Finset Function
open scoped Classical

namespace DecisiveSat

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The variable set of a forbid-clause on `U` is exactly `U`. -/
lemma varSet_forbidClause (U : Finset α) (b₀ : α → Bool) :
    varSet (forbidClause U b₀) = U := by
  unfold varSet forbidClause
  rw [Finset.image_image]
  have hid : (Prod.fst ∘ fun e => (e, !b₀ e)) = (id : α → α) := by funext e; rfl
  rw [hid, Finset.image_id]

/-- **Residual-clause analysis (§1.4).** The residual (free-literal part) of a forbid-clause
on `U` is the forbid-clause of the *same pattern* on the free sub-set of `U`. This is the
statement "substituting the assigned incident edges turns the clause into the forbid-CNF of
the restricted function on the free incident edges". -/
lemma freeLits_forbidClause (U : Finset α) (b₀ : α → Bool) (b : PAssign α) :
    (forbidClause U b₀).freeLits b = forbidClause (U.filter (fun e => b e = none)) b₀ := by
  unfold Clause.freeLits forbidClause
  ext l
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hb⟩
    exact ⟨e, ⟨he, hb⟩, rfl⟩
  · rintro ⟨e, ⟨he, hb⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hb⟩

/-- The free literals of a forbid-clause are a singleton iff exactly one variable is free. -/
lemma card_freeLits_forbidClause (U : Finset α) (b₀ : α → Bool) (b : PAssign α) :
    ((forbidClause U b₀).freeLits b).card = (U.filter (fun e => b e = none)).card := by
  rw [freeLits_forbidClause, forbidClause, Finset.card_image_of_injective]
  intro x y hxy
  exact congrArg Prod.fst hxy

/-- Parity of a sum, in `Bool`. -/
lemma parity_add (m n : ℕ) :
    decide ((m + n) % 2 = 1) = Bool.xor (decide (m % 2 = 1)) (decide (n % 2 = 1)) := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp [hm, hn]

/-- **GF(2) parity additivity.** `xorOver` splits over a disjoint union — the residual-parity
computation that makes a linear vertex's restricted constraint a parity on its free edges. -/
lemma xorOver_union {s t : Finset α} (h : Disjoint s t) (b : α → Bool) :
    xorOver (s ∪ t) b = Bool.xor (xorOver s b) (xorOver t b) := by
  unfold xorOver
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ s) (filter_subset _ t)),
    parity_add]

/-- `forbidClause U` depends only on the pattern's values on `U`. -/
lemma forbidClause_congr {U : Finset α} {b₀ b₁ : α → Bool} (h : ∀ e ∈ U, b₀ e = b₁ e) :
    forbidClause U b₀ = forbidClause U b₁ := by
  unfold forbidClause
  ext l
  simp only [mem_image]
  constructor <;> rintro ⟨e, he, rfl⟩ <;> exact ⟨e, he, by rw [h e he]⟩

/-- `xorOver U` depends only on the pattern's values on `U`. -/
lemma xorOver_congr {U : Finset α} {b₀ b₁ : α → Bool} (h : ∀ e ∈ U, b₀ e = b₁ e) :
    xorOver U b₀ = xorOver U b₁ := by
  unfold xorOver
  have hf : U.filter (fun e => b₀ e = true) = U.filter (fun e => b₁ e = true) :=
    Finset.filter_congr (fun e he => by rw [h e he])
  rw [hf]

/-- `Bool` `==` is false exactly for distinct booleans. -/
lemma beq_false_iff {x y : Bool} : (x == y) = false ↔ x ≠ y := by
  cases x <;> cases y <;> simp

/-- `Bool`-xor cancellation. -/
lemma xor_xor_cancel (x y : Bool) : Bool.xor (Bool.xor x y) y = x := by
  cases x <;> cases y <;> rfl

/-- Over a single-edge set, a constant pattern's parity is that constant. -/
lemma xorOver_card_one {F : Finset α} (h : F.card = 1) (c : Bool) :
    xorOver F (fun _ => c) = c := by
  unfold xorOver
  cases c with
  | true => simp [h]
  | false => simp

/-- A clause with no free literals that is unsatisfied is falsified (every literal has been
assigned the wrong value). §1.4, the `f = 0` case. -/
lemma falseBy_of_freeLits_empty {C : Clause α} {b : PAssign α}
    (he : C.freeLits b = ∅) (hns : ¬ Clause.satBy C b) : Clause.falseBy C b := by
  intro l hl
  have hnf : b l.1 ≠ none := by
    intro hn
    have : l ∈ C.freeLits b := by rw [Clause.freeLits, mem_filter]; exact ⟨hl, hn⟩
    rw [he] at this; exact absurd this (by simp)
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hnf
  have hne : w ≠ l.2 := fun hh => hns ⟨l, hl, show b l.1 = some l.2 by rw [hw, hh]⟩
  show b l.1 = some (!l.2)
  rw [hw, Option.some_inj]; revert hne; cases w <;> cases hl2 : l.2 <;> simp

/-! ### Membership in the hybrid formula, and the free-degree-≥2 structural lemma (Lemma D, steps 1–3) -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A clause is in a vertex's clause set iff it forbids some rejected pattern. -/
lemma mem_vertexClauses {U : Finset (Sym2 V)} {accept : (Sym2 V → Bool) → Bool}
    {C : Clause (Sym2 V)} :
    C ∈ vertexClauses U accept ↔ ∃ b₀, accept b₀ = false ∧ C = forbidClause U b₀ := by
  unfold vertexClauses
  rw [mem_image]
  constructor
  · rintro ⟨b₀, hb₀, rfl⟩
    rw [mem_filter] at hb₀
    exact ⟨b₀, hb₀.2, rfl⟩
  · rintro ⟨b₀, hacc, rfl⟩
    exact ⟨b₀, by rw [mem_filter]; exact ⟨mem_univ _, hacc⟩, rfl⟩

/-- A clause of `T(G, χ, W)` belongs to some vertex. -/
lemma mem_Tformula {χ : V → Bool} {W : Finset V} {h : V → (Sym2 V → Bool) → Bool}
    {C : Clause (Sym2 V)} :
    C ∈ Tformula G χ W h ↔
      ∃ v, C ∈ vertexClauses (incEdges G v) (if v ∈ W then h v else parityAccept G χ v) := by
  unfold Tformula
  rw [Finset.mem_biUnion]
  simp only [mem_univ, true_and]

/-- **Lemma D, steps 1–3 (machine-checked).** At a conflict-free UP fixpoint, every surviving
clause comes from a vertex of **free degree ≥ 2**. (The `f = 0` case would be a falsified
clause = CONFLICT; the `f = 1` case would be a unit clause, contradicting the fixpoint.) This
is the paper's "every surviving clause comes from a vertex of free degree ≥ 2" (§2, proof of
Lemma D). -/
lemma freeDeg_ge_two_of_surviving {χ : V → Bool} {W : Finset V}
    {h : V → (Sym2 V → Bool) → Bool} {b : PAssign (Sym2 V)}
    (hbfix : IsUPFix (Tformula G χ W h) b)
    (hnc : ¬ CNF.hasConflict (Tformula G χ W h) b)
    {v : V} {b₀ : Sym2 V → Bool}
    (hmem : forbidClause (incEdges G v) b₀ ∈ Tformula G χ W h)
    (hsurv : ¬ Clause.satBy (forbidClause (incEdges G v) b₀) b) :
    2 ≤ freeDeg G b v := by
  have hcard : ((forbidClause (incEdges G v) b₀).freeLits b).card = freeDeg G b v :=
    card_freeLits_forbidClause _ _ _
  by_contra hlt
  push_neg at hlt
  rcases (by omega : freeDeg G b v = 0 ∨ freeDeg G b v = 1) with h0 | h1
  · -- free degree 0 ⇒ falsified ⇒ CONFLICT
    apply hnc
    refine ⟨forbidClause (incEdges G v) b₀, hmem, ?_⟩
    apply falseBy_of_freeLits_empty ?_ hsurv
    rw [← card_eq_zero, hcard, h0]
  · -- free degree 1 ⇒ unit clause ⇒ not a fixpoint
    apply hbfix
    rw [CNF.hasUnit]
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (by rw [hcard]; exact h1)
    exact ⟨forbidClause (incEdges G v) b₀, hmem, l, hsurv, hl⟩

/-! #### Simple-graph distinctness (Lemma D step 4; the paper's flagged "simple-graph remark") -/

/-- In a **simple** graph, two distinct vertices share at most the one edge `s(u,v)`. -/
lemma incEdges_inter_subset {u v : V} (huv : u ≠ v) :
    incEdges G u ∩ incEdges G v ⊆ {s(u, v)} := by
  intro e he
  rw [mem_inter, incEdges, mem_filter, incEdges, mem_filter] at he
  rw [mem_singleton]
  exact (Sym2.mem_and_mem_iff huv).mp ⟨he.1.2, he.2.2⟩

/-- Hence distinct vertices share at most one incident edge. -/
lemma incEdges_inter_card {u v : V} (huv : u ≠ v) :
    (incEdges G u ∩ incEdges G v).card ≤ 1 := by
  calc (incEdges G u ∩ incEdges G v).card
      ≤ ({s(u, v)} : Finset (Sym2 V)).card := card_le_card (incEdges_inter_subset G huv)
    _ = 1 := card_singleton _

/-- **Lemma D, step 4 (machine-checked).** In a simple graph, a vertex of free degree ≥ 2 has
a free-edge set distinct from that of any other vertex. So residual clauses (whose variable
set is the source vertex's free-edge set) group cleanly *by vertex*; the groups never mix.
This is exactly the paper's §2 "simple-graph remark", which the author flagged as a step they
were least sure about. -/
lemma freeInc_distinct {b : PAssign (Sym2 V)} {u v : V} (huv : u ≠ v)
    (hu : 2 ≤ freeDeg G b u) :
    (incEdges G u).filter (fun e => b e = none)
      ≠ (incEdges G v).filter (fun e => b e = none) := by
  intro heq
  have hsub : (incEdges G u).filter (fun e => b e = none) ⊆ incEdges G u ∩ incEdges G v := by
    intro e he
    rw [mem_inter]
    refine ⟨filter_subset _ _ he, ?_⟩
    rw [heq] at he
    exact filter_subset _ _ he
  have hbad : (2 : ℕ) ≤ 1 :=
    calc 2 ≤ freeDeg G b u := hu
      _ = ((incEdges G u).filter (fun e => b e = none)).card := rfl
      _ ≤ (incEdges G u ∩ incEdges G v).card := card_le_card hsub
      _ ≤ 1 := incEdges_inter_card G huv
  omega

/-! #### The residual parity-class bijection (Lemma D step 5) -/

/-- An incident edge is free or assigned. -/
lemma incEdges_free_union_assigned (b : PAssign (Sym2 V)) (v : V) :
    (incEdges G v).filter (fun e => b e = none) ∪ (incEdges G v).filter (fun e => b e ≠ none)
      = incEdges G v := by
  ext e
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro he
    by_cases hb : b e = none
    · exact Or.inl ⟨he, hb⟩
    · exact Or.inr ⟨he, hb⟩

/-- Free and assigned incident edges are disjoint. -/
lemma incEdges_free_disjoint_assigned (b : PAssign (Sym2 V)) (v : V) :
    Disjoint ((incEdges G v).filter (fun e => b e = none))
             ((incEdges G v).filter (fun e => b e ≠ none)) := by
  rw [Finset.disjoint_left]
  intro e he hA
  rw [mem_filter] at he hA
  exact hA.2 he.2

/-- `xorOver` of a pattern over all incident edges splits into free and assigned parts. -/
lemma xorOver_incEdges_split (b : PAssign (Sym2 V)) (v : V) (b₀ : Sym2 V → Bool) :
    xorOver (incEdges G v) b₀
      = Bool.xor (xorOver ((incEdges G v).filter (fun e => b e = none)) b₀)
                 (xorOver ((incEdges G v).filter (fun e => b e ≠ none)) b₀) := by
  have h1 := xorOver_union (incEdges_free_disjoint_assigned G b v) b₀
  rwa [incEdges_free_union_assigned G b v] at h1

/-- **Lemma D step 5 (forward).** A surviving wrong-parity pattern of a linear vertex has free
part of parity `≠ p`, where `p = χ v ⊕ (parity of the assigned incident edges)`. -/
lemma parity_forward {χ : V → Bool} {b : PAssign (Sym2 V)} {v : V} {b₀ : Sym2 V → Bool}
    (hacc : parityAccept G χ v b₀ = false)
    (hns : ¬ Clause.satBy (forbidClause (incEdges G v) b₀) b) :
    xorOver ((incEdges G v).filter (fun e => b e = none)) b₀
      ≠ Bool.xor (χ v)
          (xorOver ((incEdges G v).filter (fun e => b e ≠ none)) (fun e => (b e).getD false)) := by
  -- `b₀` agrees with the actual assignment `b` on the assigned incident edges.
  have hagree : ∀ e ∈ (incEdges G v).filter (fun e => b e ≠ none), b₀ e = (b e).getD false := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨heU, hbe⟩ := he
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hbe
    have hsat : b e ≠ some (!b₀ e) := fun hcon =>
      hns ⟨(e, !b₀ e), by rw [forbidClause, mem_image]; exact ⟨e, heU, rfl⟩, hcon⟩
    rw [hw, Option.getD_some]
    rw [hw, ne_eq, Option.some_inj] at hsat
    revert hsat; cases w <;> cases hb0 : b₀ e <;> decide
  have hAeq := xorOver_congr hagree
  have hsplit := xorOver_incEdges_split G b v b₀
  have hne : xorOver (incEdges G v) b₀ ≠ χ v := by
    simp only [parityAccept] at hacc
    rwa [beq_false_iff] at hacc
  intro hcontra
  apply hne
  rw [hsplit, hAeq, hcontra]
  exact xor_xor_cancel (χ v) _

/-- **Lemma D step 5 (backward).** Every free pattern of parity `≠ p` is realized by a surviving
wrong-parity clause of the linear vertex (extend by the actual assignment on assigned edges). -/
lemma parity_backward {χ : V → Bool} {b : PAssign (Sym2 V)} {v : V} {b' : Sym2 V → Bool}
    (hb' : xorOver ((incEdges G v).filter (fun e => b e = none)) b'
            ≠ Bool.xor (χ v)
                (xorOver ((incEdges G v).filter (fun e => b e ≠ none)) (fun e => (b e).getD false))) :
    ∃ b₀, parityAccept G χ v b₀ = false
        ∧ ¬ Clause.satBy (forbidClause (incEdges G v) b₀) b
        ∧ forbidClause ((incEdges G v).filter (fun e => b e = none)) b₀
          = forbidClause ((incEdges G v).filter (fun e => b e = none)) b' := by
  refine ⟨fun e => if b e = none then b' e else (b e).getD false, ?_, ?_, ?_⟩
  · -- the extended pattern still has wrong parity on the full incident set
    simp only [parityAccept, beq_false_iff]
    have hFeq : xorOver ((incEdges G v).filter (fun e => b e = none))
                  (fun e => if b e = none then b' e else (b e).getD false)
              = xorOver ((incEdges G v).filter (fun e => b e = none)) b' :=
      xorOver_congr (fun e he => by rw [mem_filter] at he; simp [he.2])
    have hAeq : xorOver ((incEdges G v).filter (fun e => b e ≠ none))
                  (fun e => if b e = none then b' e else (b e).getD false)
              = xorOver ((incEdges G v).filter (fun e => b e ≠ none)) (fun e => (b e).getD false) :=
      xorOver_congr (fun e he => by rw [mem_filter] at he; simp [he.2])
    rw [xorOver_incEdges_split G b v _, hFeq, hAeq]
    intro hcontra
    apply hb'
    rw [← hcontra, xor_xor_cancel]
  · -- the extended clause is unsatisfied (it agrees with `b` on every assigned edge)
    rintro ⟨l, hlmem, hlsat⟩
    rw [forbidClause, mem_image] at hlmem
    obtain ⟨e, _, rfl⟩ := hlmem
    have hsat' : b e = some (! (if b e = none then b' e else (b e).getD false)) := hlsat
    by_cases hbe : b e = none
    · exact Option.some_ne_none _ (hsat'.symm.trans hbe)
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hbe
      have hb0 : (if b e = none then b' e else (b e).getD false) = w := by
        rw [if_neg hbe, hw, Option.getD_some]
      rw [hb0, hw, Option.some_inj] at hsat'
      revert hsat'; cases w <;> decide
  · -- the residual's free part is the forbid-clause of `b'` on the free edges
    apply forbidClause_congr
    intro e he
    rw [mem_filter] at he
    simp [he.2]

/-- **Lemma Peel's forcing step.** A **linear** vertex `y ∉ W` of free degree 1 produces a
surviving unit clause, so UP can still fire (used to contradict a fixpoint). -/
lemma hasUnit_of_linear_freeDeg_one {χ : V → Bool} {W : Finset V}
    {h : V → (Sym2 V → Bool) → Bool} {b : PAssign (Sym2 V)} {y : V}
    (hyW : y ∉ W) (hfd : freeDeg G b y = 1) :
    CNF.hasUnit (Tformula G χ W h) b := by
  -- choose a free pattern of the "wrong" residual parity on the single free edge
  set p := Bool.xor (χ y)
      (xorOver ((incEdges G y).filter (fun e => b e ≠ none)) (fun e => (b e).getD false)) with hp
  have hF1 : ((incEdges G y).filter (fun e => b e = none)).card = 1 := hfd
  have hb' : xorOver ((incEdges G y).filter (fun e => b e = none)) (fun _ => !p) ≠ p := by
    rw [xorOver_card_one hF1]; cases p <;> decide
  obtain ⟨b₀, hacc0, hns0, _⟩ := parity_backward G hb'
  refine ⟨forbidClause (incEdges G y) b₀, ?_, ?_⟩
  · exact (mem_Tformula G).mpr ⟨y, mem_vertexClauses.mpr ⟨b₀, by rw [if_neg hyW]; exact hacc0, rfl⟩⟩
  · -- the residual is a single free literal, i.e. a unit clause
    have hcard1 : ((forbidClause (incEdges G y) b₀).freeLits b).card = 1 := by
      rw [card_freeLits_forbidClause]; exact hfd
    obtain ⟨l, hl⟩ := card_eq_one.mp hcard1
    exact ⟨l, hns0, hl⟩

end Graph

end DecisiveSat
