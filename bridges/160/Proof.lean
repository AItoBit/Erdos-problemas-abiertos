/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/160.lean
External proof dependency https://github.com/miraleung/formal-conjectures-proofs/tree/685fd7877cffea5a0bbdba88015276fabf0b84c0/erdos-160-upper
-/
import Solution

namespace Archive160

open Filter Real

noncomputable def h (n : ℕ) : ℕ :=
  sInf {k | ∃ (colouring : Finset.Icc 1 n → Fin k), ∀ (progression : Set ℕ),
    (progression ⊆ Finset.Icc 1 n ∧ progression.IsAPOfLength 4) →
    3 ≤ (colouring '' {k | (k : ℕ) ∈ progression}).ncard}

noncomputable def rate (n : ℕ) : ℝ := (n : ℝ) ^ (Real.log 7 / Real.log 19)

theorem better_upper :
    (fun n => (h n : ℝ)) =O[atTop] rate ∧
    rate =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) :=
  Erdos160.erdos_160.better_upper

theorem sub_two_thirds :
    (fun n => (h n : ℝ)) =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) :=
  better_upper.1.trans_isLittleO better_upper.2

#print axioms better_upper
#print axioms sub_two_thirds

end Archive160
