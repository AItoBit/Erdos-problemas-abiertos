import Mathlib

/-!
# Consequences of the four-point property for Erdős 5

The hypothesis below is the consecutive-spacing form of J. Merikoski,
*Limit points of normalized prime gaps*, Theorem 1 (arXiv:1811.03008).
The sieve theorem and the dilation implication for prime gaps are not proved here.
-/

open Set
open scoped goldenRatio

namespace Erdos5Reduction

/-- Among the six pairwise distances of four ordered points, at least one lies in S. -/
def FourPoint (S : Set ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    a ∈ S ∨ b ∈ S ∨ c ∈ S ∨ a + b ∈ S ∨ b + c ∈ S ∨ a + b + c ∈ S

variable {S : Set ℝ}

/-- The arithmetic progression with spacing x. -/
theorem three_scales (h : FourPoint S) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ S ∨ 2 * x ∈ S ∨ 3 * x ∈ S := by
  have H := h x x x hx hx hx
  rw [show x + x + x = 3 * x by ring, ← two_mul] at H
  tauto

/-- The four points are 0, φ x, φ² x and φ³ x. -/
theorem golden_scales (h : FourPoint S) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ S ∨ φ * x ∈ S ∨ φ * (φ * x) ∈ S ∨ φ * (φ * (φ * x)) ∈ S := by
  have hp := mul_nonneg Real.goldenRatio_pos.le hx
  have e₁ : φ * x + x = φ * (φ * x) := by
    rw [← mul_assoc, ← sq, Real.goldenRatio_sq, add_mul, one_mul]
  have e₂ : x + φ * x = φ * (φ * x) := by rw [add_comm, e₁]
  have e₃ : φ * x + x + φ * x = φ * (φ * (φ * x)) := by
    calc
      _ = φ * (φ * x) + φ * x := by rw [e₁]
      _ = _ := by rw [← mul_add, e₁]
  have H := h (φ * x) x (φ * x) hp hx hp
  rw [e₃, e₁, e₂] at H
  tauto

/-- Either one-sided invariance would suffice. This is the contraction direction. -/
theorem full_iff_contraction (h : FourPoint S) (hn : S ⊆ Ici 0) :
    S = Ici 0 ↔ ∀ x : ℝ, φ * x ∈ S → x ∈ S := by
  constructor
  · intro hs x hx
    rw [hs] at hx ⊢
    change 0 ≤ x
    by_contra! hneg
    exact (not_lt_of_ge (show 0 ≤ φ * x from hx)) (mul_neg_of_pos_of_neg Real.goldenRatio_pos hneg)
  · intro hc
    apply hn.antisymm
    intro x hx
    rcases golden_scales h (show 0 ≤ x from hx) with ht | ht | ht | ht
    · exact ht
    · exact hc _ ht
    · exact hc _ (hc _ ht)
    · exact hc _ (hc _ (hc _ ht))

/-- The expansion direction uses the same four points at scale x / φ³. -/
theorem full_iff_expansion (h : FourPoint S) (hn : S ⊆ Ici 0) :
    S = Ici 0 ↔ ∀ x ∈ S, φ * x ∈ S := by
  constructor
  · intro hs x hx
    rw [hs] at hx ⊢
    exact mul_nonneg Real.goldenRatio_pos.le hx
  · intro he
    apply hn.antisymm
    intro x hx
    let y := x / φ / φ / φ
    have hy : 0 ≤ y := by
      have hp := Real.goldenRatio_pos.le
      exact div_nonneg (div_nonneg (div_nonneg hx hp) hp) hp
    have eq : φ * (φ * (φ * y)) = x := by
      dsimp [y]
      rw [mul_div_cancel₀ _ Real.goldenRatio_ne_zero,
        mul_div_cancel₀ _ Real.goldenRatio_ne_zero, mul_div_cancel₀ _ Real.goldenRatio_ne_zero]
    rw [← eq]
    rcases golden_scales h hy with ht | ht | ht | ht
    · exact he _ (he _ (he _ ht))
    · exact he _ (he _ ht)
    · exact he _ ht
    · exact ht

/-- A missing interval wider than its left endpoint forces a closed interval. -/
theorem forced_interval (h : FourPoint S) (hc : IsClosed S) {a b : ℝ}
    (ha : 0 ≤ a) (hw : 2 * a < b) (hole : ∀ t : ℝ, a < t → t < b → t ∉ S) :
    Icc (3 * a) (2 * b - a) ⊆ S := by
  rw [← closure_Ioo (show 3 * a ≠ 2 * b - a by linarith)]
  refine closure_minimal ?_ hc
  intro t ht
  obtain ⟨hl, hu⟩ := (show 3 * a < t ∧ t < 2 * b - a from ht)
  obtain ⟨y, hay, hy⟩ := exists_between
    (show a < min (t - 2 * a) (2 * b - t) from lt_min (by linarith) (by linarith))
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp hy
  let x := (t - y) / 2
  have hax : a < x := by dsimp [x]; linarith
  have hsum : x + y < b := by dsimp [x]; linarith
  have hx : 0 ≤ x := ha.trans hax.le
  have H := h x y x hx (ha.trans hay.le) hx
  rw [show x + y + x = t by dsimp [x]; ring] at H
  rcases H with h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact (hole x hax (by linarith) h₁).elim
  · exact (hole y hay (by linarith) h₂).elim
  · exact (hole x hax (by linarith) h₃).elim
  · exact (hole (x + y) (by linarith) hsum h₄).elim
  · exact (hole (y + x) (by linarith) (by linarith) h₅).elim
  · exact h₆

end Erdos5Reduction

#print axioms Erdos5Reduction.three_scales
#print axioms Erdos5Reduction.golden_scales
#print axioms Erdos5Reduction.full_iff_contraction
#print axioms Erdos5Reduction.full_iff_expansion
#print axioms Erdos5Reduction.forced_interval
