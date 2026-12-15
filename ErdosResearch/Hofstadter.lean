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
The predicate below is copied from FormalConjectures/ErdosProblems/422.lean
at 14eb1c54bf0c1aa233582e763917bfcf506e9803. The remaining declarations are
a self-contained treatment of the linear bound. See also upstream PR 8545.
The existence of a total sequence is a separate question.
-/

open Filter

namespace Erdos422

def IsHofstadterQ (f : ℕ+ → ℕ+) : Prop :=
  f 1 = 1 ∧ f 2 = 1 ∧
  ∀ n : ℕ+, 2 < n →
    f (n - 1) < n ∧ f (n - 2) < n ∧ f n = f (n - f (n - 1)) + f (n - f (n - 2))

/-- The recurrence can be evaluated at the next index only if this bound holds. -/
theorem pointwise_bound {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) (n : ℕ+) : f n ≤ n := by
  by_cases hn : n = 1
  · simp only [hn, hf.1, le_refl]
  have h : (1 : ℕ+) < n := lt_of_le_of_ne one_le (Ne.symm hn)
  have hnext : (1 : ℕ+) + 1 < n + 1 :=
    PNat.lt_add_one_iff.mpr (PNat.add_one_le_iff.mpr h)
  have hdom := (hf.2.2 (n + 1) hnext).1
  rw [PNat.add_sub, PNat.lt_add_one_iff] at hdom
  exact hdom

def erdos_422.variants.growth_rate.answer : ℕ+ → ℝ := fun n => n

/-- The Big-O formulation in the December 12 catalogue with the explicit answer g(n) = n. -/
theorem erdos_422.variants.growth_rate :
    ∀ f : ℕ+ → ℕ+, IsHofstadterQ f →
    (fun n ↦ (f n : ℝ)) =O[atTop] erdos_422.variants.growth_rate.answer := by
  intro f hf
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall ?_⟩
  intro n
  change ‖((f n : ℕ) : ℝ)‖ ≤ 1 * ‖((n : ℕ) : ℝ)‖
  rw [Real.norm_natCast, Real.norm_natCast, one_mul]
  exact Nat.cast_le.mpr ((PNat.coe_le_coe _ _).mpr (pointwise_bound hf n))

#print axioms pointwise_bound
#print axioms erdos_422.variants.growth_rate

end Erdos422
