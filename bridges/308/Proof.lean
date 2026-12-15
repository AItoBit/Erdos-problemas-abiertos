/- Statement adapted from Formal Conjectures, Apache 2.0, copyright The Formal Conjectures Authors.
Proof by Ilia Pauzner, reproduced separately from
https://github.com/ilpauzner/formal-conjectures/blob/aae19076afe4b8272ee9ad67ffa068c55c91943f/FormalConjectures/ErdosProblems/308.lean
-/
import Repro308

open Filter Erdos308

namespace Archive308

theorem all_N : ∀ N ≥ 1, ∃ m, representable N = Set.Icc 1 m := by
  intro N _
  exact ⟨_, all_N_main N⟩

#print axioms all_N

end Archive308
