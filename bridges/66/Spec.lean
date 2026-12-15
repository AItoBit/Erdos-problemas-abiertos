/- Adapted from Formal Conjectures, Apache 2.0, copyright 2025 The Formal Conjectures Authors.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/66.lean -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

open Filter AdditiveCombinatorics
open scoped Topology

namespace Frozen66

def Target : Prop := ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
    Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)

def LimitOne : Prop :=
  ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1)

end Frozen66
