import DecisiveSat.GraphCore
import DecisiveSat.Sat

/-!
# Layer B/C bridge: the hybrid Tseitin formula `T(G, χ, W)`

Ties the graph layer (`GraphCore`) to the SAT layer (`Sat`): the variables are the edges
`Sym2 V`, and each vertex contributes its direct-encoding clause set (§1.1).
-/

open Finset Function
open scoped Classical

namespace DecisiveSat

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Incident edges of `v` in `G` — the set `U_v` of §1.1. -/
def incEdges (v : V) : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∈ e)

/-- Acceptance predicate of a **linear** vertex `v` (§1.1): accept pattern `b` iff
`⊕_{e ∈ U_v} b_e = χ v`. -/
def parityAccept (χ : V → Bool) (v : V) : (Sym2 V → Bool) → Bool :=
  fun b => xorOver (incEdges G v) b == χ v

/-- The hybrid Tseitin formula `T(G, χ, W)` (§1.1), direct ("forbid") encoding, **no
auxiliary variables**. For `v ∉ W` the vertex is linear (parity constraint); for `v ∈ W`
it carries the arbitrary Boolean function `h v` (constraint `h v = 1`).

Faithfulness: `T(G, χ, ∅)` is the pure Tseitin formula of REPORT §4.4 (every vertex
linear). The upper bound (Theorem 1) is insensitive to the functions `h v` (Remark after
Thm 1), so we do **not** require `h v` to be non-affine. -/
noncomputable def Tformula (χ : V → Bool) (W : Finset V)
    (h : V → (Sym2 V → Bool) → Bool) : CNF (Sym2 V) :=
  Finset.univ.biUnion (fun v =>
    vertexClauses (incEdges G v) (if v ∈ W then h v else parityAccept G χ v))

/-- Free degree of `v` under partial assignment `b` (§1.4): number of incident edges still
unassigned. -/
def freeDeg (b : PAssign (Sym2 V)) (v : V) : ℕ :=
  ((incEdges G v).filter (fun e => b e = none)).card

/-- Core incident edges are a subset of all incident edges. -/
lemma coreInc_subset_incEdges (v : V) : coreInc G v ⊆ incEdges G v := by
  intro e he
  rw [coreInc, mem_filter] at he
  rw [incEdges, mem_filter]
  exact ⟨twoCoreEdges_subset G he.1, he.2⟩

/-- An incident edge of `v` is either a core edge or a tree edge. -/
lemma incEdges_eq_core_union_tree (v : V) :
    incEdges G v = coreInc G v ∪ (incEdges G v \ twoCoreEdges G) := by
  rw [coreInc]
  ext e
  simp only [mem_union, mem_filter, mem_sdiff, incEdges]
  constructor
  · intro he
    by_cases hc : e ∈ twoCoreEdges G
    · exact Or.inl ⟨hc, he.2⟩
    · exact Or.inr ⟨he, hc⟩
  · rintro (⟨hc, hv⟩ | ⟨he, _⟩)
    · exact ⟨twoCoreEdges_subset G hc, hv⟩
    · exact he

end DecisiveSat
