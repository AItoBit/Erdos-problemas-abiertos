/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/123.lean
External proof dependency https://github.com/MendozaLab/erdos-experiments/tree/2ae29f91b18e370f1a299ffb952153260ca55c95/proofs/erdos123-snug
-/
import SnugBridge

namespace Archive123

open Filter Submonoid
open scoped Pointwise

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

theorem snug :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∃ A : Finset ℕ, (A : Set ℕ) ⊆ ↑(powers 2) * ↑(powers 3) * ↑(powers 5) ∧ IsSnug ε A ∧
        ∑ x ∈ A, x = n :=
  SnugBridge.erdos_123_powers_2_3_5_snug

#print axioms snug

end Archive123
