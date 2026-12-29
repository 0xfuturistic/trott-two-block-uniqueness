import Candidate
#print axioms OMA.solution
#print axioms Trott.single_endpoint_unique
#print axioms Trott.corrected_spacing
#print axioms Trott.shared_shape

#check OMA.solution
#check Trott.single_endpoint_unique
#check Trott.corrected_spacing
#check Trott.shared_shape

open Lean in
run_cmd do
  for n in [`OMA.solution, `Trott.single_endpoint_unique, `Trott.corrected_spacing,
            `Trott.shared_shape, `Trott.two_blocks_unique, `Trott.disjoint,
            `Close.complete, `Pade.gap27, `Pade.large27] do
    for ax in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
