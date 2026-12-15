import Mathlib

/-!
# Erdős 409. An explicit bound for the totient-plus-one hitting time

For any positive starting value some prime hit occurs within 4√n steps.
The sharper bound in the accompanying note is independent of this proof.
-/

open Filter
open scoped Nat

namespace Erdos409

/-- All divisors of the cofactor are proper divisors of n. -/
theorem cofactor_bound {n q : ℕ} (hq : q ∣ n) (hlt : q < n) (hpos : 0 < q) :
    φ n + q ≤ n := by
  have hn : n ≠ 0 := by omega
  have hnot : n ∉ q.divisors := by
    intro h
    exact hlt.not_ge (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors h))
  have hs : insert n q.divisors ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors_self _ hn
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hq, hn⟩
  have hsum : (∑ d ∈ insert n q.divisors, φ d) ≤ ∑ d ∈ n.divisors, φ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  rwa [Finset.sum_insert hnot, Nat.sum_totient, Nat.sum_totient] at hsum

/-- A square bound avoids rounding a square root at each step. -/
theorem prime_hit (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, ((φ · + 1)^[i] n).Prime ∧ i^2 ≤ 16 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, hp, by simp⟩
    by_cases h1 : n = 1
    · subst n
      exact ⟨1, by norm_num [Function.iterate_one, Nat.totient_one], by decide⟩
    let q := n / n.minFac
    have hq : n.minFac ≤ q := Nat.minFac_le_div hn hp
    have hfac : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime h1).two_le
    have h2 : 2 ≤ q := hmin.trans hq
    have hlt : q < n := by nlinarith
    have hsq : n ≤ q^2 := by nlinarith
    have hd := cofactor_bound (show q ∣ n from ⟨n.minFac, by rw [mul_comm, hfac]⟩)
      hlt (by omega)
    obtain ⟨i, hi, hbound⟩ := ih (φ n + 1) (by omega) (by omega)
    have hiq : i < 4*q := by
      by_contra! h
      nlinarith [mul_self_le_mul_self (Nat.zero_le _) h]
    refine ⟨i + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hi
    · rw [show (i + 1)^2 = i^2 + 2*i + 1 by ring]
      omega

noncomputable def erdos_409.parts.i.isBigO.answer (n : ℕ) : ℝ := Real.sqrt n

/-- The archived Big-O question with an explicit square-root comparison function. -/
theorem erdos_409.parts.i.isBigO (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =O[atTop] erdos_409.parts.i.isBigO.answer := by
  refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨i, hi, hi'⟩ := prime_hit n hn
  have hci : c n ≤ i := (h n hn).2 hi
  have hiR : (i : ℝ)^2 ≤ 16 * n := by exact_mod_cast hi'
  have hcR : (c n : ℝ) ≤ i := by exact_mod_cast hci
  change ‖(c n : ℝ)‖ ≤ 4 * ‖Real.sqrt n‖
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply hcR.trans
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]

#print axioms cofactor_bound
#print axioms prime_hit
#print axioms erdos_409.parts.i.isBigO

noncomputable def erdos_409.parts.i.isLittleO.answer (n : ℕ) : ℝ :=
  Real.sqrt n * Real.log n

/-- A logarithmic loss beyond the square-root bound yields a strict little-o estimate. -/
theorem erdos_409.parts.i.isLittleO (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =o[atTop] erdos_409.parts.i.isLittleO.answer := by
  have hlog : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => Real.log n) :=
    (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [mul_one]
    using! (erdos_409.parts.i.isBigO c h).mul_isLittleO hlog

#print axioms erdos_409.parts.i.isLittleO


/-- Search only the indices i with i² ≤ 16 n. -/
def primeSteps (n : ℕ) : Finset ℕ :=
  (Finset.range ((16 * n).sqrt + 1)).filter (fun i => ((φ · + 1)^[i] n).Prime)

def erdos_409.parts.i.answer (n : ℕ) : ℕ :=
  if h : (primeSteps n).Nonempty then (primeSteps n).min' h else 0

/-- Bounded search computes the first hit. This gives no matching lower bound. -/
theorem erdos_409.parts.i (n : ℕ) (hn : 0 < n) :
    IsLeast { i | (φ · + 1)^[i] n |>.Prime } (erdos_409.parts.i.answer n) := by
  obtain ⟨i, hi, hi'⟩ := prime_hit n hn
  have hle : i ≤ (16 * n).sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using hi')
  have hne : (primeSteps n).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hi⟩⟩
  rw [erdos_409.parts.i.answer, dite_eq_left hne]
  have hm := Finset.mem_filter.mp (Finset.min'_mem (primeSteps n) hne)
  refine ⟨hm.2, ?_⟩
  intro j hj
  by_cases h : j < (16 * n).sqrt + 1
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hj⟩)
  · exact (Finset.mem_range.mp hm.1).le.trans (le_of_not_gt h)

#print axioms erdos_409.parts.i

end Erdos409
