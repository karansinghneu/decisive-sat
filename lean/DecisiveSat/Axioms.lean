import DecisiveSat.Theorems

/-!
# Axiom check (machine-checkable evidence for the "0 sorries" claim)

Run `lake env lean DecisiveSat/Axioms.lean` from the `lean/` directory. For each main result it
prints the axioms the proof depends on. A sorry-free result depends only on `propext`,
`Classical.choice`, `Quot.sound`; a result that still used `sorry` would additionally show
`sorryAx`. The captured output is committed alongside as `axioms_output.txt`, so the claim is
checkable from the repository rather than asserted in prose.
-/

#print axioms DecisiveSat.theorem1
#print axioms DecisiveSat.cor2_i
#print axioms DecisiveSat.cor2_ii
#print axioms DecisiveSat.cor2_c_bound
#print axioms DecisiveSat.lemmaD
#print axioms DecisiveSat.lemmaPeel
