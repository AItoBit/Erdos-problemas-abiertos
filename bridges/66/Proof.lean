/- Uses Chengyi Fang's MathLab development at
https://github.com/F1Justin/MathLab/tree/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean -/
import Erdos66.RecheckSpec
import FormalConjectures.ErdosProblems.«66»

open Filter AdditiveCombinatorics
open scoped Topology

namespace Archive66

theorem limit_one : Frozen66.LimitOne := by
  obtain ⟨A, _, _, hA⟩ := Erdos66.prescribed_sumRep 1 one_pos
  exact ⟨A, hA⟩

theorem nonzero_limit : Frozen66.Target := by
  obtain ⟨A, hA⟩ := limit_one
  exact ⟨A, 1, one_ne_zero, hA⟩

/-- Classify all real limit values when the set is unrestricted. -/
theorem attainable_iff (c : ℝ) :
    (∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔ 0 ≤ c := by
  constructor
  · rintro ⟨A, h⟩
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  · intro hc
    rcases hc.eq_or_lt with h | h
    · subst c
      refine ⟨∅, ?_⟩
      have hz : ∀ n, sumRep (∅ : Set ℕ) n = 0 := by
        intro n
        rw [Erdos66.sumRep_eq_ncard]
        simp
      simp only [hz, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · obtain ⟨A, _, _, hA⟩ := Erdos66.prescribed_sumRep c h
      exact ⟨A, hA⟩

#print axioms limit_one
#print axioms nonzero_limit
#print axioms attainable_iff

end Archive66
