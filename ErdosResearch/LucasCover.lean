import Mathlib

/-!
# Unbounded least prime factors in Erdős 276

The statement modeled here comes from the Erdős archive. The main question remains separate.
-/

namespace LucasCover

/-- The coprimality condition in Erdős 276 is equivalent to avoiding every finite
set of primes simultaneously. In particular, a construction in which finitely many
primes account for the compositeness of every term cannot answer this question. -/
theorem no_cover_iff (a : ℕ → ℕ) :
    (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1) ↔
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ k, ∀ p ∈ S, ¬ p ∣ a k := by
  constructor
  · intro h S hS
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS p hp).pos
    obtain ⟨k, hk⟩ := h (2 * ∏ p ∈ S, p) (by omega)
    refine ⟨k, fun p hp hd ↦ ?_⟩
    have hprod : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q : ℕ ↦ q) hp
    have hdiv := Nat.dvd_gcd (dvd_mul_of_dvd_right hprod 2) hd
    rw [hk] at hdiv
    exact (hS p hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
  · intro h n hn
    obtain ⟨k, hk⟩ := h n.primeFactors fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1
    refine ⟨k, ?_⟩
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    have hpn := hd.trans (Nat.gcd_dvd_left n (a k))
    exact hk p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
      (hd.trans (Nat.gcd_dvd_right n (a k)))

/-- The quadratic form obtained from the square invariant found by Lema.
It flips sign at each step of the recurrence. -/
theorem sign_change (x y : ℤ) :
    y^2 + y * (x+y) - (x+y)^2 = -(x^2 + x*y - y^2) := by
  ring

/-- All orbit points are on the union of two conics, including after reduction
modulo a prime. -/
theorem square_invariant (a : ℕ → ℤ) (h : ∀ i, a (i+2) = a i + a (i+1)) (n : ℕ) :
    (a n ^ 2 + a n * a (n+1) - a (n+1) ^ 2)^2 =
      (a 0 ^ 2 + a 0 * a 1 - a 1 ^ 2)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 from rfl, h, sign_change, neg_sq]
    exact ih

#print axioms no_cover_iff
#print axioms sign_change
#print axioms square_invariant

end LucasCover
