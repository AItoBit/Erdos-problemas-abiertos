import Mathlib

/-! A reusable certificate lemma for the denominator exclusion in Erdős 68. -/
namespace Erdos68Certificate

/-- Two Farey neighbours trap only fractions of large denominator. -/
theorem denominator_ge_sum {a b c d p q : ℕ}
    (hdet : b * c = a * d + 1) (hlo : a * q < b * p) (hhi : d * p < c * q) :
    b + d ≤ q := by
  have h₁ := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlo)
  have h₂ := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hhi)
  have h₃ := congrArg (fun z : ℕ => z * q) hdet
  simp only [Nat.succ_eq_add_one] at h₁ h₂
  nlinarith only [h₁, h₂, h₃]

#print axioms denominator_ge_sum

/-- A verifier can certify an entire interval using integer arithmetic only. -/
theorem exclude_interval {a b c d m lo hi bound p q : ℕ}
    (hdet : b * c = a * d + 1) (hl : a * m < lo * b) (hu : hi * d < c * m)
    (hgap : bound < b + d) (hq : 0 < q) (hbound : q ≤ bound)
    (hlo : lo * q ≤ p * m) (hhi : p * m ≤ hi * q) : False := by
  have h₁ : a * q < b * p := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right hl hq
    have h₂ := Nat.mul_le_mul_left b hlo
    have h₃ := Nat.mul_le_mul_right m h
    nlinarith only [h₁, h₂, h₃]
  have h₂ : d * p < c * q := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right hu hq
    have h₂ := Nat.mul_le_mul_left d hhi
    have h₃ := Nat.mul_le_mul_right m h
    nlinarith only [h₁, h₂, h₃]
  exact (not_le_of_gt hgap) ((denominator_ge_sum hdet h₁ h₂).trans hbound)

#print axioms exclude_interval

end Erdos68Certificate
