import Mathlib

/-!
# Local obstructions for Erdős problem 9

This concerns the prime-plus-two-powers representation in
https://www.erdosproblems.com/9. Both exponents may be zero or equal.
The existence of a completely obstructed odd progression is left open.
-/

namespace Erdos9Reduction

variable {q : ℕ} [NeZero q]

/-- At least one choice of exponents leaves a unit as the prime residue. -/
def Admissible (a : ZMod q) : Prop :=
  ∃ k l : ℕ, IsUnit (a - (2 : ZMod q) ^ k - 2 ^ l)

/-- A representation with a prime larger than the modulus forces admissibility. -/
theorem admissible_of_large_prime {a : ZMod q} {p k l : ℕ}
    (hp : p.Prime) (hlarge : q < p)
    (heq : (p : ZMod q) + 2 ^ k + 2 ^ l = a) : Admissible a := by
  refine ⟨k, l, ?_⟩
  rw [← heq, show (p : ZMod q) + 2 ^ k + 2 ^ l - 2 ^ k - 2 ^ l = p by ring]
  exact (ZMod.isUnit_iff_coprime p q).2
    (hp.coprime_iff_not_dvd.2 (fun hd =>
      (not_le_of_gt hlarge) (Nat.le_of_dvd (NeZero.pos q) hd)))

/-- The same exponents work for arbitrarily large prime summands. -/
theorem admissible_iff (a : ZMod q) :
    Admissible a ↔ ∃ k l : ℕ, ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      (p : ZMod q) + 2 ^ k + 2 ^ l = a := by
  constructor
  · rintro ⟨k, l, h⟩
    refine ⟨k, l, fun B => ?_⟩
    obtain ⟨p, hB, hp, heq⟩ := Nat.forall_exists_prime_gt_and_eq_mod h B
    refine ⟨p, hB, hp, ?_⟩
    rw [heq]
    ring
  · rintro ⟨k, l, h⟩
    obtain ⟨p, hq, hp, heq⟩ := h q
    exact admissible_of_large_prime hp hq heq

/-- A blocked class contains at most (q + 1) K² represented numbers below 2^K. -/
theorem blocked_card_le {a : ZMod q} (h : ¬ Admissible a) (K : ℕ)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n < 2 ^ K ∧ (n : ZMod q) = a ∧
      ∃ p k l : ℕ, p.Prime ∧ n = p + 2 ^ k + 2 ^ l) :
    s.card ≤ (q + 1) * K * K := by
  let t := (Finset.range (q + 1) ×ˢ Finset.range K) ×ˢ Finset.range K
  let f : (ℕ × ℕ) × ℕ → ℕ := fun x => x.1.1 + 2 ^ x.1.2 + 2 ^ x.2
  have sub : s ⊆ t.image f := by
    intro n hn
    obtain ⟨hK, ha, p, k, l, hp, rfl⟩ := hs n hn
    have hq : p ≤ q := by
      by_contra! hlarge
      apply h
      apply admissible_of_large_prime (k := k) (l := l) hp hlarge
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using ha
    have hk : k < K := by
      by_contra! hle
      apply hK.not_ge
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        (le_trans (Nat.le_add_left _ p) (Nat.le_add_right _ _))
    have hl : l < K := by
      by_contra! hle
      apply hK.not_ge
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle) (Nat.le_add_left _ _)
    refine Finset.mem_image.mpr ⟨((p, k), l), ?_, rfl⟩
    simp only [t, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le hq, hk⟩, hl⟩
  calc
    s.card ≤ (t.image f).card := Finset.card_le_card sub
    _ ≤ t.card := Finset.card_image_le
    _ = (q + 1) * K * K := by simp only [t, Finset.card_product, Finset.card_range]

end Erdos9Reduction

#print axioms Erdos9Reduction.admissible_of_large_prime
#print axioms Erdos9Reduction.admissible_iff
#print axioms Erdos9Reduction.blocked_card_le
