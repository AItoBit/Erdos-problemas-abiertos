/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Finite cases of Erdős problem 1056

The definition is from the Formal Conjectures Authors, Apache-2.0,
https://github.com/google-deepmind/formal-conjectures/blob/14eb1c54bf0c1aa233582e763917bfcf506e9803/FormalConjectures/ErdosProblems/1056.lean

The theorem checks three finite cases of https://www.erdosproblems.com/1056.
It makes no claim for arbitrarily large numbers of intervals.
-/

open Nat
namespace Erdos1056

/-- Each half-open interval cut out by adjacent boundaries has product one modulo `p`. -/
def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k,
    (∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n) ≡ 1 [MOD p]

/--
The next three cases of [Prime Puzzles, Problem 27](https://primepuzzles.net/problems/prob_027.htm).
For $k = 4$ take $p = 23$. For $k = 5,6$ use the first five or all six intervals modulo $71$.
Every interval in these examples has length at least two.
-/
theorem erdos_1056.variants.four_to_six (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 6) :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
      AllModProdEqualsOne p boundaries := by
  have spaced {m : ℕ} (b : Fin m → ℕ) (h : ∀ i j, i < j → b i + 2 ≤ b j) :
      StrictMono b := by
    intro i j hij
    have := h i j hij
    omega
  interval_cases k
  · refine ⟨23, by decide, ![2, 5, 9, 12, 22], spaced _ (by decide), ?_⟩
    unfold AllModProdEqualsOne
    decide
  · refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64], spaced _ (by decide), ?_⟩
    unfold AllModProdEqualsOne
    decide
  · refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64, 71], spaced _ (by decide), ?_⟩
    unfold AllModProdEqualsOne
    decide

end Erdos1056

#print axioms Erdos1056.erdos_1056.variants.four_to_six
