import Mathlib

/-!
# Layer B: SAT semantics over edge variables (all bespoke)

Faithful model of the CNF/UP/Gauss machinery of `GAUSS_COVER_PROOF.md` §1.1–§1.3.
Everything here is generic over a finite variable type `α` (instantiated with `Sym2 V`
— the edges — in the formula layer).

Modeling notes (each tied to the paper):

* `Lit`, `Clause`, `CNF`  : literals / clauses (disjunctions) / CNF (conjunction).
  A `CNF` is a `Finset` of clauses, i.e. duplicate clauses are merged (§1.1).
* `PAssign`               : a partial assignment (`none` = unassigned), modeling the
  partial edge-assignment `β` of §1.4.
* `forbidClause U b`      : the clause false **only** at the pattern `b` on `U` — the
  atom of the direct "forbid" encoding (§1.1).
* `vertexClauses U accept`: a vertex's clause set = one `forbidClause` per non-accepting
  pattern (§1.1). For a parity vertex this is the complete parity CNF; for a nonlinear
  vertex, the forbid-CNF of its arbitrary Boolean function.
* `UPStep`, `UPReaches`, `IsUPFix` : unit propagation as a (nondeterministic) small-step
  relation and its fixpoints (§1.3 "UP to a fixpoint").
* `parityCNF`, `IsAllParityClasses` : the Gauss extractor's view (§1.3) — grouping
  surviving clauses by variable set and recognizing complete parity classes.
* `Decided`               : UP+Gauss returns SAT or CONFLICT (not OPEN).  **Conservative
  model**: we fold in UP-conflict and the "all surviving groups are complete parity
  classes" case (the SAT side and the parity-complete CONFLICT side of Gauss), but we do
  **not** model the extra CONFLICTs that full Gaussian elimination can discover among
  leftover clauses. This makes `Decided` an *under-approximation* of the true UP+Gauss
  "decided"; see `README`/`STATUS.md`. For an **upper bound** on `sbGauss` this is the
  safe direction: fewer decided branches ⇒ fewer backdoors ⇒ a *larger* `sbGauss`, so a
  proof of `sbGauss ≤ cov` against this model holds a fortiori for exact UP+Gauss.
* `IsStrongBackdoor`, `sbGauss` : the WGS-2003 strong backdoor and its minimum size (§1.3).
-/

open Finset Function
open scoped Classical

namespace DecisiveSat

/-- A literal `(x, b)`: satisfied by an assignment that gives variable `x` the value `b`. -/
abbrev Lit (α : Type*) := α × Bool
/-- A clause: a disjunction of literals, stored as a finite set. -/
abbrev Clause (α : Type*) := Finset (Lit α)
/-- A CNF: a conjunction of clauses, stored as a finite set (duplicate clauses merged). -/
abbrev CNF (α : Type*) := Finset (Clause α)
/-- A partial assignment: `none` means unassigned. -/
abbrev PAssign (α : Type*) := α → Option Bool

variable {α : Type*} [DecidableEq α]

/-- A literal is satisfied by `a` when `a` gives its variable its value. -/
def Lit.satBy (l : Lit α) (a : PAssign α) : Prop := a l.1 = some l.2
/-- A literal is falsified by `a` when `a` gives its variable the opposite value. -/
def Lit.falseBy (l : Lit α) (a : PAssign α) : Prop := a l.1 = some (!l.2)

/-- A clause is satisfied when some literal is. -/
def Clause.satBy (C : Clause α) (a : PAssign α) : Prop := ∃ l ∈ C, Lit.satBy l a
/-- A clause is falsified when every literal is (so the empty clause is falsified). -/
def Clause.falseBy (C : Clause α) (a : PAssign α) : Prop := ∀ l ∈ C, Lit.falseBy l a
/-- The unassigned literals of a clause. -/
noncomputable def Clause.freeLits (C : Clause α) (a : PAssign α) : Finset (Lit α) :=
  C.filter (fun l => a l.1 = none)
/-- `C` is a **unit clause** forcing literal `l`: not satisfied, with `l` its unique
unassigned literal (so every other literal is falsified and `l` must be set true). -/
def Clause.isUnit (C : Clause α) (a : PAssign α) (l : Lit α) : Prop :=
  ¬ C.satBy a ∧ C.freeLits a = {l}

/-- Some clause is falsified: UP would report CONFLICT. -/
def CNF.hasConflict (φ : CNF α) (a : PAssign α) : Prop := ∃ C ∈ φ, Clause.falseBy C a
/-- Every clause is satisfied. -/
def CNF.allSat (φ : CNF α) (a : PAssign α) : Prop := ∀ C ∈ φ, Clause.satBy C a
/-- Some clause is unit: UP can still fire. -/
def CNF.hasUnit (φ : CNF α) (a : PAssign α) : Prop := ∃ C ∈ φ, ∃ l, Clause.isUnit C a l
/-- The surviving (unsatisfied) clauses under `a`. -/
noncomputable def CNF.surviving (φ : CNF α) (a : PAssign α) : Finset (Clause α) :=
  φ.filter (fun C => ¬ Clause.satBy C a)

/-- The **residual clauses** under `a` (§1.4): for each surviving clause, substitute the
assigned incident literals (all falsified, since the clause is unsatisfied) and keep only
the free literals. This is exactly what the Gauss extractor groups and reads off. A residual
clause is empty iff its parent clause is falsified (CONFLICT); a singleton iff its parent is
a unit clause. -/
noncomputable def CNF.residualClauses (φ : CNF α) (a : PAssign α) : Finset (Clause α) :=
  (φ.filter (fun C => ¬ Clause.satBy C a)).image (fun C => Clause.freeLits C a)

/-- `a` extends to `b` (every value set in `a` is kept in `b`). -/
def Extends (a b : PAssign α) : Prop := ∀ x v, a x = some v → b x = some v
/-- `a` has domain exactly `S`. -/
def domainEq (a : PAssign α) (S : Finset α) : Prop := ∀ x, a x ≠ none ↔ x ∈ S

/-- One unit-propagation step: pick a unit clause and set its forced literal. -/
def UPStep (φ : CNF α) (a a' : PAssign α) : Prop :=
  ∃ C ∈ φ, ∃ l, Clause.isUnit C a l ∧ a' = Function.update a l.1 (some l.2)

/-- `UPReaches φ a b`: `b` is reachable from `a` by a sequence of unit-propagation steps. -/
def UPReaches (φ : CNF α) : PAssign α → PAssign α → Prop :=
  Relation.ReflTransGen (UPStep φ)

/-- `b` is a UP fixpoint for `φ`: no unit clause remains. -/
def IsUPFix (φ : CNF α) (b : PAssign α) : Prop := ¬ CNF.hasUnit φ b

variable [Fintype α]

/-- The clause false **only** at the pattern `b` on variable set `U`: for each `x ∈ U` the
literal `(x, !(b x))` (satisfied iff `x` disagrees with `b`). (§1.1) -/
def forbidClause (U : Finset α) (b : α → Bool) : Clause α := U.image (fun x => (x, !b x))

/-- Parity of a pattern over `U` (as a `Bool`; `true` = odd number of `true`s). -/
def xorOver (U : Finset α) (b : α → Bool) : Bool :=
  decide ((U.filter (fun x => b x = true)).card % 2 = 1)

/-- A vertex's clause set under the direct encoding (§1.1): one `forbidClause` for each
pattern the vertex **rejects** (`accept b = false`). -/
noncomputable def vertexClauses (U : Finset α) (accept : (α → Bool) → Bool) : CNF α :=
  (Finset.univ.filter (fun b : α → Bool => accept b = false)).image (forbidClause U)

/-- The variable set of a clause. -/
def varSet (C : Clause α) : Finset α := C.image Prod.fst

/-- The complete parity class of `⊕_{x∈U} x = p`: forbid every pattern of the wrong
parity. This is exactly the group of clauses the Gauss extractor turns into one XOR row. -/
noncomputable def parityCNF (U : Finset α) (p : Bool) : CNF α :=
  vertexClauses U (fun b => xorOver U b == p)

/-- The surviving clauses, grouped by variable set, are **all complete parity classes**:
every surviving clause's group equals some `parityCNF U p`. Under this condition the Gauss
extractor leaves no non-parity clause, so the GF(2) system alone decides the branch. (§1.3) -/
def IsAllParityClasses (ψ : CNF α) : Prop :=
  ∀ C ∈ ψ, ∃ p : Bool, ψ.filter (fun D => varSet D = varSet C) = parityCNF (varSet C) p

/-- **UP+Gauss decides the branch `a`** (returns SAT or CONFLICT, not OPEN).  Conservative
under-approximation; see the file header. -/
def Decided (φ : CNF α) (a : PAssign α) : Prop :=
  ∃ b, UPReaches φ a b ∧
    (CNF.hasConflict φ b ∨ (IsUPFix φ b ∧ IsAllParityClasses (CNF.residualClauses φ b)))

/-- `S` is a **strong UP+Gauss backdoor**: every assignment with domain exactly `S` yields
a decided residual (§1.3). (The partial assignment encodes `α : S → {0,1}` and the residual
`T|α` is read off `Decided φ a`.) -/
def IsStrongBackdoor (φ : CNF α) (S : Finset α) : Prop :=
  ∀ a : PAssign α, domainEq a S → Decided φ a

/-- `sb_gauss(φ)` = minimum size of a strong UP+Gauss backdoor (§1.3). -/
noncomputable def sbGauss (φ : CNF α) : ℕ :=
  sInf {n | ∃ S : Finset α, IsStrongBackdoor φ S ∧ S.card = n}

end DecisiveSat
