import Mathlib

/-!
# A finite-permutation obstruction to transitive kites

Motivated by Leader, Russell and Walters (2011), Corollary 2. We apply a rational
projection to the squared distances on the finite set. Every projected four-tuple
satisfies a strict averaging identity. Summation turns that identity into rigidity.
-/

namespace Kite

lemma averaging {ι : Type*} [Fintype ι] (u : ι → ℝ) (b c d : Equiv.Perm ι)
    (h : ∀ i, u (b i) + u (b i) + u (b i) - u i - u (c i) - u (d i) = 0) :
    ∀ i, u (b i) = u i := by
  let cost := fun i => u i ^ 2 + u (c i) ^ 2 + u (d i) ^ 2 - 3 * u (b i) ^ 2
  have split (i : ι) : cost i = (u i - u (b i)) ^ 2 +
      (u (c i) - u (b i)) ^ 2 + (u (d i) - u (b i)) ^ 2 := by
    dsimp [cost]
    linear_combination -2 * u (b i) * h i
  have positive (i : ι) : 0 ≤ cost i := by rw [split]; positivity
  have total : ∑ i, cost i = 0 := by
    simp only [cost, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [c.sum_comp (fun i => u i ^ 2), d.sum_comp (fun i => u i ^ 2),
      b.sum_comp (fun i => u i ^ 2)]
    ring
  intro i
  have le := Finset.single_le_sum (f := cost) (fun j _ => positive j) (Finset.mem_univ i)
  rw [total, split] at le
  have he : (u i - u (b i)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u (c i) - u (b i)), sq_nonneg (u (d i) - u (b i))]
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp he)).symm

theorem collapse {ι : Type*} [Fintype ι] (u : ι → ℝ) (b c d : Equiv.Perm ι)
    (t : ℝ) (ht : Transcendental ℚ t)
    (h : ∀ i, t * (u (b i) + u (b i) + u (b i) - u i - u (c i) - u (d i)) = u (b i) - u i) :
    ∀ i, u (b i) = u i := by
  let v := fun i => u (b i) + u (b i) + u (b i) - u i - u (c i) - u (d i)
  let N := Submodule.span ℚ (Set.range v)
  have gen (i : ι) : v i ∈ N := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨P,hP⟩ := Submodule.exists_isCompl N
  let f : ℝ →ₗ[ℚ] ℝ := P.projection N hP.symm
  have ker (x : ℝ) : f x = 0 ↔ x ∈ N := Submodule.projection_apply_eq_zero_iff hP.symm
  have avg := averaging (fun x => f (u x)) b c d (by
    intro i
    simpa only [v, map_sub, map_add] using (ker (v i)).mpr (gen i))
  have mem (i : ι) : u (b i) - u i ∈ N := by
    rw [← ker, map_sub]
    exact sub_eq_zero.mpr (avg i)
  have stable : ∀ x ∈ N, t • x ∈ N := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => t • y ∈ N) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩
      change t * (u (b i) + u (b i) + u (b i) - u i - u (c i) - u (d i)) ∈ N
      rw [h]
      exact mem i
    · rw [smul_zero]
      exact N.zero_mem
    · intro a z _ _ ha hz
      rw [smul_add]
      exact N.add_mem ha hz
    · intro r a _ ha
      rw [smul_comm]
      exact N.smul_mem r ha
  intro i
  by_contra hn
  have nonzero : N ≠ ⊥ := by
    intro he
    have hm := mem i
    rw [he, Submodule.mem_bot, sub_eq_zero] at hm
    exact hn hm
  have fg : N.FG := Submodule.fg_span (Set.finite_range v)
  exact ht (isIntegral_of_smul_mem_submodule N nonzero fg t stable).isAlgebraic

#print axioms averaging
#print axioms collapse

end Kite
