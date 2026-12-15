/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See ../../LICENSE.
Definitions and the two final implications adapted from Formal Conjectures
at 91804c04e56b45f7b1a8c398737b9df77a3118d8, files
FormalConjecturesForMathlib/NumberTheory/{AdditivelyComplete,PracticalNumbers}.lean
and FormalConjectures/ErdosProblems/18.lean.

External input: vinnor/erdos-18 at 92de2ab5d5025fc5bb20edaa04705f958e517d11.
This file imports the proved theorem, not an assumption about the bound.
-/
import Mathlib
import Erdos18.MainTheorem

open Filter Asymptotics Real

namespace Archive18

def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

def IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums n.divisors

noncomputable def practicalH (n : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun m =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums D}

theorem representation :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → ∀ t : ℕ, 1 ≤ t → t ≤ n.factorial →
      ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n.factorial ∧ 0 < d) ∧
        S.sum id = t ∧ (S.card : ℝ) ≤ C * (Real.log n) ^ 5 :=
  Erdos18.erdos18_alpha5

theorem practical_factorial (n : ℕ) (hn : 2 ≤ n) : IsPractical n.factorial := by
  intro t ht
  by_cases h : t = 0
  · exact ⟨∅, by simp, by simp [h]⟩
  obtain ⟨_, hC⟩ := representation
  obtain ⟨S, hS, he, _⟩ := hC n hn t (by omega) ht
  refine ⟨S, ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(hS d hd).1, Nat.factorial_ne_zero _⟩
  · simpa only [id_eq] using he.symm

theorem erdos_18c :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) < (log n) ^ C := by
  obtain ⟨C, hC⟩ := representation
  refine ⟨6, by norm_num, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually (eventually_gt_atTop |C|)]
    with n hn hlog
  have hp : 0 < log n := (abs_nonneg C).trans_lt hlog
  have hub : practicalH n.factorial ≤ ⌊|C| * (log n)^5⌋₊ := by
    simp only [practicalH, Finset.sup_le_iff, Finset.mem_Icc]
    intro t ht
    obtain ⟨S, hS, he, hcard⟩ := hC n hn t ht.1 ht.2
    have hsub : S ⊆ n.factorial.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(hS d hd).1, Nat.factorial_ne_zero _⟩
    have hmem : t ∈ subsetSums (S : Set ℕ) :=
      ⟨S, Set.Subset.rfl, by simpa only [id_eq] using he.symm⟩
    apply le_trans (b := S.card)
    · exact Nat.sInf_le ⟨S, hsub, rfl, hmem⟩
    · exact (Nat.le_floor (hcard.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))))
  calc
    (practicalH n.factorial : ℝ) ≤ (⌊|C| * (log n)^5⌋₊ : ℝ) := by exact_mod_cast hub
    _ ≤ |C| * (log n)^5 := Nat.floor_le (by positivity)
    _ < log n * (log n)^5 := mul_lt_mul_of_pos_right hlog (by positivity)
    _ = (log n) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

theorem erdos_18b :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (practicalH n.factorial : ℝ) < (n : ℝ) ^ ε := by
  obtain ⟨C, _, hC⟩ := erdos_18c
  intro ε hε
  filter_upwards [hC, (isLittleO_log_rpow_rpow_atTop C hε).natCast_atTop.bound one_pos]
    with n hn hlog
  apply hn.trans_le
  refine (le_abs_self _).trans ?_
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] using hlog

theorem erdos_18a :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, IsPractical m ∧
      (practicalH m : ℝ) < (log (log m)) ^ C := by
  obtain ⟨C, hC, hbound⟩ := erdos_18c
  refine ⟨C, hC, frequently_atTop.mpr fun N ↦ ?_⟩
  have hexp := (Real.summable_pow_div_factorial (exp 1)).tendsto_atTop_zero
  obtain ⟨n, hn, hn₂, hfact, hb⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop 2).and ((hexp.eventually (gt_mem_nhds one_pos)).and hbound))).exists
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : exp n < (n.factorial : ℝ) := by
    have hp : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    simpa only [← Real.exp_nat_mul, mul_one] using (div_lt_one hp).mp hfact
  refine ⟨n.factorial, hn.trans n.self_le_factorial, practical_factorial n hn₂, hb.trans_le ?_⟩
  have hlog : (n : ℝ) < log n.factorial :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he)).mpr he
  exact Real.rpow_le_rpow (log_nonneg hn')
    (Real.log_le_log (zero_lt_one.trans_le hn') hlog.le) hC.le

#print axioms representation
#print axioms practical_factorial
#print axioms erdos_18c
#print axioms erdos_18b
#print axioms erdos_18a

end Archive18
