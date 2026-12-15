/- Adapted from Formal Conjectures, Apache 2.0, copyright The Formal Conjectures Authors.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/114.lean
The mathematical proof and formalization are due to Teng Zhang.
https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108/blob/f40d41fa0a73b47d19f36574ed06c0fab387b5f1/lean/EHP/MainTheorem.lean
-/
import EHP.MainTheorem

open Polynomial MeasureTheory Filter
open scoped ENNReal

namespace Archive114

def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

noncomputable def lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p)

theorem erdos_114 :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  intro n hn p hp hd
  simpa only [lemniscateLength, lemniscate, eval_sub, eval_pow, eval_X, eval_one] using
    (EHP.erdos_herzog_piranian n p hn hp hd).1

theorem equality (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    lemniscateLength p = lemniscateLength (X ^ n - 1) ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X-C z₀)^n - C (Complex.exp (θ*Complex.I)) := by
  simpa only [lemniscateLength, lemniscate, eval_sub, eval_pow, eval_X, eval_one] using
    (EHP.erdos_herzog_piranian n p hn hp hd).2

#print axioms erdos_114
#print axioms equality

end Archive114
