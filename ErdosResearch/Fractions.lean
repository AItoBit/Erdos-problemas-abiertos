import Mathlib

/-!
# Distinct unit fractions in Erdős 242

We use explicit formulas for all positive numerators up to three, for
three residue classes with a variable numerator and for the fourth
numerator outside the residue 1 modulo 24.
-/

namespace Erdos242Fractions

def Good (a n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (a / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Split the second summand of a two-term decomposition. -/
lemma split_second {a n u v : ℕ} (hu : 0 < u) (hv : 1 < v) (huv : u ≤ v)
    (e : (a / n : ℚ) = 1 / u + 1 / v) : Good a n := by
  refine ⟨u, v+1, v*(v+1), hu, by omega, ?_, ?_⟩
  · nlinarith
  · rw [e]
    push_cast
    have h : (0 : ℚ) < v := by exact_mod_cast (show 0 < v by omega)
    rw [add_assoc]
    congr 1
    field_simp
    <;> ring

/-- Covers a divisor of n and also all n for numerator one. -/
theorem divisible (a t : ℕ) (ha : 0 < a) (ht : 2 ≤ t) : Good a (a*t) := by
  have ht' : 0 < t := by omega
  apply split_second (u := t+1) (v := t*(t+1)) (by omega) (by nlinarith) (by nlinarith)
  push_cast
  field_simp
  <;> ring

/-- If a*t = n+1, the first two denominators before splitting are t and n*t. -/
theorem successor {a n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t) (h : a*t = n+1) : Good a n := by
  have hn' : 0 < n := by omega
  apply split_second (u := t) (v := n*t) ht (by nlinarith) (by nlinarith)
  have he : (a : ℚ) * t = n + 1 := by exact_mod_cast h
  push_cast
  field_simp
  <;> nlinarith

/-- If b*t = n+1 then b/n = 1/t + 1/(n*t). Insert 1/n between them. -/
theorem insert_middle {b n t : ℕ} (ht : 1 < t) (hlt : t < n) (h : b*t = n+1) :
    Good (b+1) n := by
  refine ⟨t,n,n*t,by omega,hlt,by nlinarith,?_⟩
  have he : (b : ℚ) * t = n + 1 := by exact_mod_cast h
  have ht' : 0 < t := by omega
  have hn : 0 < n := by omega
  push_cast
  field_simp
  <;> nlinarith

/-- If b*t = n, split 1/n using n+1 and n*(n+1). -/
theorem insert_split {b n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t) (hlt : t ≤ n)
    (h : b*t = n) : Good (b+1) n := by
  have hn' : 0 < n := by omega
  apply split_second ht (show 1 < n from hn) hlt
  have he : (b : ℚ) * t = n := by exact_mod_cast h
  push_cast
  field_simp
  <;> nlinarith

theorem small (a n : ℕ) (ha : 1 ≤ a) (hu : a ≤ 3) (hn : 3 ≤ n) : Good a n := by
  interval_cases a
  · simpa only [one_mul] using divisible 1 n (by decide) (by omega)
  · exact insert_split (b := 1) (t := n) (by omega) (by omega) le_rfl (one_mul n)
  · by_cases h : n % 2 = 0
    · exact insert_split (b := 2) (t := n/2) (by omega) (by omega) (by omega) (by omega)
    · exact insert_middle (b := 2) (t := n/2+1) (by omega) (by omega) (by omega)

theorem schinzel_small (a : ℕ) (ha : 0 < a) (hu : a ≤ 3) :
    ∀ᶠ n in Filter.atTop, Good a n := by
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  exact small a n ha hu hn

lemma five_mod_eight (n : ℕ) (h : n % 8 = 5) : Good 4 n := by
  let t := n / 8 + 1
  have he : 8*t = n+3 := by dsimp [t]; omega
  have ht : 0 < t := by omega
  have hn : 5 ≤ n := by omega
  have hn' : 0 < n := by omega
  refine ⟨2*t,n*t,2*(n*t),by omega,by nlinarith,by nlinarith,?_⟩
  have e : (8 : ℚ) * t = n+3 := by exact_mod_cast he
  push_cast
  field_simp
  <;> nlinarith

theorem four_mod24 (n : ℕ) (hn : 2 < n) (hr : n % 24 ≠ 1) : Good 4 n := by
  have hn' : 0 < n := by omega
  by_cases heven : n % 2 = 0
  · apply split_second (u := n/2) (v := n/2) (by omega) (by omega) le_rfl
    have h : (2 : ℚ) * ((n/2 : ℕ) : ℚ) = n := by exact_mod_cast (show 2*(n/2) = n by omega)
    have h' : 0 < n/2 := by omega
    field_simp
    <;> nlinarith
  by_cases h₃ : n % 3 = 0
  · exact insert_split (b := 3) (t := n/3) (by omega) (by omega) (by omega) (by omega)
  by_cases h₂ : n % 3 = 2
  · exact insert_middle (b := 3) (t := n/3+1) (by omega) (by omega) (by omega)
  by_cases h₈ : n % 8 = 5
  · exact five_mod_eight n h₈
  have h₄ : n % 4 = 3 := by
    have r := Nat.mod_lt n (by decide : 0 < 24)
    have m₂ := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 24)
    have m₃ := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 24)
    have m₄ := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 24)
    have m₈ := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 24)
    rw [← m₂] at heven
    rw [← m₃] at h₂ h₃
    rw [← m₈] at h₈
    rw [← m₄]
    generalize n % 24 = k at hr heven h₂ h₃ h₈ r ⊢
    interval_cases k <;> first | rfl | contradiction | omega
  exact successor (t := n/4+1) (by omega) (by omega) (by omega)

#print axioms split_second
#print axioms divisible
#print axioms successor
#print axioms insert_middle
#print axioms insert_split
#print axioms small
#print axioms schinzel_small
#print axioms five_mod_eight
#print axioms four_mod24

end Erdos242Fractions
