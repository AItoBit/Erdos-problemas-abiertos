import Mathlib

/-!
# The discrete obstruction in Erdős 263(i)

The statement modeled here comes from the Erdős archive. The main question remains separate.
-/

namespace ReciprocalTail

open Filter
open scoped Topology

/-- An orbit of the shifted Sylvester recurrence cannot track exact squaring
with relative error tending to zero. The initial comparison leaves a permanent gap. -/
theorem no_tracking (x a : ℕ → ℕ) (ha : ∀ i, 0 < a i)
    (hx : ∀ i, x (i+1) = x i * (x i + 1)) (hs : ∀ i, a (i+1) = a i ^ 2) :
    ¬ Tendsto (fun i ↦ (x i : ℝ) / a i) atTop (𝓝 1) := by
  intro ht
  have pos (i : ℕ) : (0 : ℝ) < a i := by exact_mod_cast ha i
  let r (i : ℕ) := (x i : ℝ) / a i
  have step (i : ℕ) : r (i+1) = r i * (((x i : ℝ) + 1) / a i) := by
    dsimp [r]
    rw [hx, hs]
    push_cast
    rw [div_mul_div_comm, pow_two]
  have low (i : ℕ) : r i < 1 ↔ x i < a i := by
    unfold r
    rw [div_lt_one (pos i)]
    norm_cast
  by_cases h : x 0 < a 0
  · have hb (i : ℕ) : r i ≤ r 0 := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hlt : x i < a i := (low i).mp (ih.trans_lt ((low 0).mpr h))
        rw [step]
        have hle : (x i : ℝ) + 1 ≤ a i := by exact_mod_cast (show x i + 1 ≤ a i by omega)
        exact (mul_le_of_le_one_right (by unfold r; positivity)
          ((div_le_one (pos i)).mpr hle)).trans ih
    exact (not_le_of_gt ((low 0).mpr h)) (le_of_tendsto ht (Eventually.of_forall hb))
  · have grow (i : ℕ) (hi : 1 ≤ r i) : r i < r (i+1) := by
      have hu : a i ≤ x i := le_of_not_gt fun hlt ↦ (not_lt_of_ge hi) ((low i).mpr hlt)
      have hu' : (a i : ℝ) < x i + 1 := by exact_mod_cast Nat.lt_succ_of_le hu
      rw [step]
      exact lt_mul_of_one_lt_right (by linarith : 0 < r i) ((one_lt_div (pos i)).mpr hu')
    have h0 : 1 ≤ r 0 := le_of_not_gt fun e ↦ h ((low 0).mp e)
    have h1 := h0.trans_lt (grow 0 h0)
    have hb (i : ℕ) (hi : 1 ≤ i) : r 1 ≤ r i := by
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact ih.trans (grow j (h1.le.trans ih)).le
    exact (not_le_of_gt h1) (ge_of_tendsto ht (eventually_atTop.2 ⟨1, hb⟩))

#print axioms no_tracking

end ReciprocalTail
