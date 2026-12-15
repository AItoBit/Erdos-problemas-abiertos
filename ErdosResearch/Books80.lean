import Mathlib

/-! Scalar consequence of the two incidence counts for Erdős 80.
The graph identities and their proofs are given separately in the accompanying note. -/
namespace Erdos80Incidence

/-- Here m counts edges, t counts triangles, b denotes the booksize, u is the
sum of squares of edge triangle counts, and s and w are the unweighted and
weighted sums of endpoint degree excess over n. -/
theorem defect_bound {n m t b u s w D : ℝ}
    (ht : 0 < t) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hcover : m ≤ 3 * t) (hdeg : -(m * D) ≤ s)
    (hedge : b * s - w ≤ 3 * b * t - u)
    (htri : w ≤ 2 * u - n * t) (hsq : u ≤ 3 * b * t) :
    n ≤ (6 + 3 * D) * b := by
  have h₁ := mul_le_mul_of_nonneg_left hdeg hb
  have h₂ := mul_le_mul_of_nonneg_right hcover (mul_nonneg hb hD)
  apply le_of_mul_le_mul_right _ ht
  nlinarith only [h₁, h₂, hedge, htri, hsq]

#print axioms defect_bound

/-- The nonnegative degree excess case includes the exact quarter-density boundary. -/
theorem quarter_bound {n m t b u s w : ℝ}
    (ht : 0 < t) (hb : 0 ≤ b) (hcover : m ≤ 3 * t) (hdeg : 0 ≤ s)
    (hedge : b * s - w ≤ 3 * b * t - u)
    (htri : w ≤ 2 * u - n * t) (hsq : u ≤ 3 * b * t) :
    n ≤ 6 * b := by
  have h := defect_bound (D := 0) ht hb (by norm_num) hcover
    (by simpa using hdeg) hedge htri hsq
  simpa using h

#print axioms quarter_bound

end Erdos80Incidence
