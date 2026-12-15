import Mathlib

/-!
# Two inequalities for the odd covering problem

The finite comparison is the single-coordinate replacement in Section 2 of
the accompanying note on Erdős 7. The third-moment estimate is from Section 4.
The full covering problem and the numerical threshold are outside this module.
-/

namespace Erdos7Comparison

/-- Number of indicator functions that hold among the first n labels. -/
def hits (e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => hits e n + (if e n then 1 else 0)

/-- Successive differences of a function on natural numbers. -/
def diff (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1) - f n

theorem hits_le (e : ℕ → Bool) (n : ℕ) : hits e n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [hits]
    split <;> omega

/-- Assign active labels their increments in the full list. -/
theorem pointwise (f : ℕ → ℝ) (hc : Monotone (diff f)) (e : ℕ → Bool) (n : ℕ) :
    f (hits e n) ≤ f 0 + ∑ i ∈ Finset.range n, if e i then diff f i else 0 := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [hits, Finset.sum_range_succ, ← add_assoc]
    by_cases h : e n = true
    · simp only [ite_eq_left h]
      have hd := hc (hits_le e n)
      calc
        f (hits e n + 1) = f (hits e n) + diff f (hits e n) := by
          unfold diff
          ring
        _ ≤ _ := add_le_add ih hd
    · simpa only [ite_eq_right h, add_zero] using ih

/-- A nonnegative increasing convex test of an indicator count. If the u
are nonincreasing, the right side is the expectation for nested events. -/
theorem finite_comparison {α : Type*} (s : Finset α) (w : α → ℝ)
    (e : α → ℕ → Bool) (u f : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hmass : ∑ x ∈ s, w x ≤ 1)
    (hu : ∀ i < n, (∑ x ∈ s, if e x i then w x else 0) ≤ u i)
    (h0 : 0 ≤ f 0) (hm : Monotone f) (hc : Monotone (diff f)) :
    (∑ x ∈ s, w x * f (hits (e x) n)) ≤
      f 0 + ∑ i ∈ Finset.range n, u i * diff f i := by
  calc
    _ ≤ ∑ x ∈ s, w x * (f 0 + ∑ i ∈ Finset.range n,
        if e x i then diff f i else 0) := by
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (pointwise f hc (e x) n) (hw x hx)
    _ = (∑ x ∈ s, w x) * f 0 + ∑ i ∈ Finset.range n,
        (∑ x ∈ s, if e x i then w x else 0) * diff f i := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := s) (t := Finset.range n)]
      simp only [mul_ite, ite_mul, mul_zero, zero_mul]
    _ ≤ _ := by
      refine add_le_add ?_ (Finset.sum_le_sum ?_)
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass h0
      · intro i hi
        exact mul_le_mul_of_nonneg_right (hu i (Finset.mem_range.mp hi))
          (sub_nonneg.mpr (hm (Nat.le_succ i)))

/-- Cubic majorant for the mass lost above a clipping threshold. -/
theorem cubic_majorant (x k : ℝ) (hx : 0 ≤ x) (hk : 0 ≤ k) :
    27 * k ^ 2 * max (x - k) 0 ≤ 4 * x ^ 3 := by
  rcases le_total k x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hp : 0 ≤ (2 * x - 3 * k) ^ 2 * (x + 3 * k) := by positivity
    linarith only [hp]
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    positivity

end Erdos7Comparison

#print axioms Erdos7Comparison.hits_le
#print axioms Erdos7Comparison.pointwise
#print axioms Erdos7Comparison.finite_comparison
#print axioms Erdos7Comparison.cubic_majorant
