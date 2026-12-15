import Mathlib

/-!
# Erdős 52 for short intervals far from the origin

For an arbitrary subset of [M, M + L] with M > L², a product determines
the ordered pair up to swapping. This gives a quadratic lower bound on
the product set. See https://www.erdosproblems.com/52.
-/

open scoped Pointwise

namespace Erdos52Far

/-- A collision in this interval determines the sum. -/
theorem sum_of_product {M L x y z w : ℤ} (h : L^2 < M)
    (hx : M ≤ x ∧ x ≤ M + L) (hy : M ≤ y ∧ y ≤ M + L)
    (hz : M ≤ z ∧ z ≤ M + L) (hw : M ≤ w ∧ w ≤ M + L)
    (he : x*y = z*w) : x + y = z + w := by
  have hp : 0 ≤ M := (sq_nonneg L).trans h.le
  have bounds {a b : ℤ} (ha : M ≤ a ∧ a ≤ M + L) (hb : M ≤ b ∧ b ≤ M + L) :
      0 ≤ (a-M)*(b-M) ∧ (a-M)*(b-M) ≤ L^2 := by
    have h₁ : 0 ≤ a-M := by omega
    have h₂ : 0 ≤ b-M := by omega
    rw [sq]
    exact ⟨mul_nonneg h₁ h₂, mul_le_mul (by omega) (by omega) h₂ (by omega)⟩
  obtain ⟨h₁, h₂⟩ := bounds hx hy
  obtain ⟨h₃, h₄⟩ := bounds hz hw
  rcases lt_trichotomy (x+y) (z+w) with lt | eq | gt
  · have hh : M * (x+y+1) ≤ M * (z+w) := mul_le_mul_of_nonneg_left (by omega) hp
    have hid : M * (x+y+1) - M * (z+w) = M + (z-M)*(w-M) - (x-M)*(y-M) := by
      linear_combination he
    omega
  · exact eq
  · have hh : M * (z+w+1) ≤ M * (x+y) := mul_le_mul_of_nonneg_left (by omega) hp
    have hid : M * (z+w+1) - M * (x+y) = M + (x-M)*(y-M) - (z-M)*(w-M) := by
      linear_combination -he
    omega

/-- A product and a single ordering bit encode an ordered pair. -/
theorem card_sq_le_twice_product (A : Finset ℤ) {M L : ℤ} (h : L^2 < M)
    (hA : ∀ a ∈ A, M ≤ a ∧ a ≤ M + L) : A.card ^ 2 ≤ 2 * (A * A).card := by
  let f : ℤ × ℤ → ℤ × Bool := fun u => (u.1 * u.2, decide (u.1 ≤ u.2))
  have hi : Set.InjOn f (↑(A ×ˢ A) : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw e
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hz, hw⟩ := Finset.mem_product.mp hzw
    have hp : x*y = z*w := congrArg Prod.fst e
    have hb : decide (x ≤ y) = decide (z ≤ w) := congrArg Prod.snd e
    have hs := sum_of_product h (hA x hx) (hA y hy) (hA z hz) (hA w hw) hp
    have hz' : (x-z)*(x-w) = 0 := by
      linear_combination x * hs - hp
    rcases mul_eq_zero.mp hz' with h₁ | h₂
    · exact Prod.ext (by change x = z; omega) (by change y = w; omega)
    · by_cases hxy' : x ≤ y
      · have hzw' : z ≤ w := of_decide_eq_true (hb.symm.trans (decide_eq_true hxy'))
        exact Prod.ext (by change x = z; omega) (by change y = w; omega)
      · have hzw' : ¬ z ≤ w := by
          intro hzw'
          exact hxy' (of_decide_eq_true (hb.trans (decide_eq_true hzw')))
        exact Prod.ext (by change x = z; omega) (by change y = w; omega)
  have sub : (A ×ˢ A).image f ⊆ (A * A) ×ˢ (Finset.univ : Finset Bool) := by
    intro b hb
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_product.mpr ⟨Finset.mem_mul.mpr ⟨x, hx, y, hy, rfl⟩, Finset.mem_univ _⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_iff.mpr hi, Finset.card_product, Finset.card_product] at hc
  simpa only [sq, show (Finset.univ : Finset Bool).card = 2 by decide,
    mul_comm (A * A).card 2] using hc

#print axioms sum_of_product
#print axioms card_sq_le_twice_product

end Erdos52Far
