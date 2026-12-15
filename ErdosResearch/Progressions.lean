import Mathlib

/-!
# Erdős 142. Passing the logarithmic barrier

Analytic implication for any counting function satisfying the quantitative
bound in OAI.Erdos3.QuantitativeDensityBound. This module does not import
the external proof or identify the two definitions of progression.
-/

open Filter

namespace Erdos142

theorem logarithmic_bound_of_density (r : ℕ → ℕ)
    (h : ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
      ∀ N : ℕ, 3 ≤ N →
        (r N : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))) :
    (fun N => (r N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  obtain ⟨C, c, η, hC, hc, hη, hr⟩ := h
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hP : Tendsto (fun n : ℕ => (Real.log (Real.log n)) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hT
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (3 : ℕ), hL.eventually (eventually_gt_atTop 0),
    hT.eventually (eventually_gt_atTop 0), hL.eventually (eventually_ge_atTop (C / ε)),
    hP.eventually (eventually_ge_atTop (2 / c))] with n hn hl ht hCe hcp
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : C ≤ Real.log n * ε := (div_le_iff₀ hε).mp hCe
  have h2 : (2 : ℝ) ≤ Real.log (Real.log n) ^ η * c := (div_le_iff₀ hc).mp hcp
  have h3 : -c * Real.log (Real.log n) ^ (1 + η) ≤
      -(Real.log (Real.log n) + Real.log (Real.log n)) := by
    rw [Real.rpow_add ht, Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left h2 ht.le]
  change ‖(r n : ℝ)‖ ≤ ε * ‖(n : ℝ) / Real.log n‖
  rw [Real.norm_natCast, Real.norm_of_nonneg (div_nonneg hnR hl.le)]
  refine (hr n hn).trans ?_
  calc
    _ ≤ (Real.log n * ε) * n * Real.exp (-(Real.log (Real.log n) + Real.log (Real.log n))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 hnR) (Real.exp_le_exp.mpr h3)
        (Real.exp_pos _).le (by positivity)
    _ = ε * (n / Real.log n) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log hl]
      field_simp

#print axioms logarithmic_bound_of_density

end Erdos142
