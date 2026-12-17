module
public import PortImports
public import Mathlib.NumberTheory.Transcendental.Liouville.Residual

@[expose] public section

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
    rw [Equiv.sum_comp c (fun i => u i ^ 2), Equiv.sum_comp d (fun i => u i ^ 2),
      Equiv.sum_comp b (fun i => u i ^ 2)]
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


open scoped RealInnerProductSpace

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recover the relation on all squared distances from just the six distances of a kite. -/
theorem metric_relation (A B C D : E) (a t : ℝ) (ht : t * (2-a) = 1)
    (hB : dist B A ^ 2 = 4) (hC : dist C A ^ 2 = 2+2*a)
    (hD : dist D A ^ 2 = 2+2*a) (hCB : dist C B ^ 2 = 2-2*a)
    (hDB : dist D B ^ 2 = 2-2*a) (hCD : dist C D ^ 2 = 4*(1-a^2)) (z : E) :
    t * (dist B z ^ 2 + dist B z ^ 2 + dist B z ^ 2 - dist A z ^ 2 -
      dist C z ^ 2 - dist D z ^ 2) = dist B z ^ 2 - dist A z ^ 2 := by
  let X := B - A
  let Y := C - A
  let Z := D - A
  have bx : ‖X‖ ^ 2 = 4 := by simpa only [X, dist_eq_norm] using hB
  have cy : ‖Y‖ ^ 2 = 2+2*a := by simpa only [Y, dist_eq_norm] using hC
  have dz : ‖Z‖ ^ 2 = 2+2*a := by simpa only [Z, dist_eq_norm] using hD
  have pol (v w : E) : dist v w ^ 2 =
      ‖v-A‖ ^ 2 - 2 * ⟪v-A,w-A⟫ + ‖w-A‖ ^ 2 := by
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right, dist_eq_norm]
  have yx : ⟪Y,X⟫ = 2+2*a := by
    change ‖C-A‖ ^ 2 = _ at cy
    change ‖B-A‖ ^ 2 = _ at bx
    dsimp [Y,X]
    linarith [pol C B]
  have zx : ⟪Z,X⟫ = 2+2*a := by
    change ‖D-A‖ ^ 2 = _ at dz
    change ‖B-A‖ ^ 2 = _ at bx
    dsimp [Z,X]
    linarith [pol D B]
  have yz : ⟪Y,Z⟫ = 2*a*(1+a) := by
    change ‖C-A‖ ^ 2 = _ at cy
    change ‖D-A‖ ^ 2 = _ at dz
    dsimp [Y,Z]
    linarith [pol C D]
  have rel : Y + Z - (1+a) • X = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_right,
      inner_add_right, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, bx,cy,dz,
      real_inner_comm Y X,real_inner_comm Z X,real_inner_comm Y Z,yx,zx,yz]
    ring
  have proj := congrArg (fun w : E => ⟪w,z-A⟫) rel
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left] at proj
  have factor : dist B z ^ 2 + dist B z ^ 2 + dist B z ^ 2 - dist A z ^ 2 -
      dist C z ^ 2 - dist D z ^ 2 = (2-a)*(dist B z ^ 2 - dist A z ^ 2) := by
    rw [pol B z, pol C z, pol D z, dist_comm A z, dist_eq_norm z A]
    dsimp [X,Y,Z] at bx cy dz proj
    rw [bx,cy,dz]
    linear_combination 2 * proj
  rw [factor, ← mul_assoc, ht, one_mul]

def TransitiveSet (S : Set E) : Prop :=
  S.Finite ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ g : E ≃ᵢ E, g '' S = S ∧ g x = y

omit [InnerProductSpace ℝ E] in
lemma perm_distance {S : Set E} (hs : TransitiveSet S)
    {A B : E} (ha : A ∈ S) (hb : B ∈ S) :
    ∃ b : Equiv.Perm S, ∀ i : S, dist A (b i).val = dist B i.val := by
  obtain ⟨g,hg,h⟩ := hs.2 B hb A ha
  have bij : Set.BijOn g S S := by
    have hp : Set.BijOn g S (g '' S) := g.injective.bijOn_image
    rwa [hg] at hp
  refine ⟨Set.BijOn.equiv g bij, ?_⟩
  intro i
  change dist A (g i.val) = dist B i.val
  rw [← h, g.isometry.dist_eq]

theorem obstruction {S : Set E} (hs : TransitiveSet S)
    {A B C D : E} (ha : A ∈ S) (hb : B ∈ S) (hc : C ∈ S) (hd : D ∈ S)
    (a t : ℝ) (htr : Transcendental ℚ t) (ht : t * (2-a) = 1)
    (hB : dist B A ^ 2 = 4) (hC : dist C A ^ 2 = 2+2*a)
    (hD : dist D A ^ 2 = 2+2*a) (hCB : dist C B ^ 2 = 2-2*a)
    (hDB : dist D B ^ 2 = 2-2*a) (hCD : dist C D ^ 2 = 4*(1-a^2)) : False := by
  let _ := hs.1.fintype
  obtain ⟨b,hb'⟩ := perm_distance hs ha hb
  obtain ⟨c,hc'⟩ := perm_distance hs ha hc
  obtain ⟨d,hd'⟩ := perm_distance hs ha hd
  have bad := collapse (fun i : S => dist A i.val ^ 2) b c d t htr (by
    intro i
    rw [hb',hc',hd']
    exact metric_relation A B C D a t ht hB hC hD hCB hDB hCD i.val) ⟨A,ha⟩
  rw [hb'] at bad
  change dist B A ^ 2 = dist A A ^ 2 at bad
  norm_num [hB] at bad

end Geometry

#print axioms metric_relation
#print axioms perm_distance
#print axioms obstruction

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 (fun i => if i = 0 then x else y)

lemma dsq (x y u v : ℝ) : dist (pt x y) (pt u v) ^ 2 = (x-u)^2 + (y-v)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [pt, Real.dist_eq, sq_abs]

def IsSubtransitive {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (Y : Set (EuclideanSpace ℝ (Fin m))), TransitiveSet Y ∧
    ∃ p : A → EuclideanSpace ℝ (Fin m),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∀ a, p a ∈ Y

theorem circle_obstruction :
    ∃ S : Set Plane, S.Finite ∧ S.Nonempty ∧ S.ncard ≤ 4 ∧
      (∀ x ∈ S, dist x (pt 0 0) = 1) ∧ ¬ IsSubtransitive S := by
  obtain ⟨t,ht,hl,hu⟩ := dense_liouville.exists_between (by norm_num : (1:ℝ)/2 < 1)
  have hli : Liouville t := ht
  have htr : Transcendental ℚ t := fun h =>
    hli.transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  have hp : 0 < t := by linarith
  let a := 2 - 1/t
  have prod : t * (2-a) = 1 := by dsimp [a]; rw [sub_sub_cancel]; field_simp
  have pos : 0 < a := by
    apply pos_of_mul_pos_right _ hp.le
    linarith
  have lt : a < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  let y := Real.sqrt (1-a^2)
  have hy : y^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  let A := pt (-1) 0
  let B := pt 1 0
  let C := pt a y
  let D := pt a (-y)
  let S : Set Plane := {A,B,C,D}
  refine ⟨S, by simp [S], ⟨A,by simp [S]⟩, ?_, ?_, ?_⟩
  · have h₁ := Set.ncard_insert_le A ({B,C,D} : Set Plane)
    have h₂ := Set.ncard_insert_le B ({C,D} : Set Plane)
    have h₃ := Set.ncard_insert_le C ({D} : Set Plane)
    rw [Set.ncard_singleton] at h₃
    change (insert A ({B,C,D} : Set Plane)).ncard ≤ 4
    omega
  · intro x hx
    have sq : dist x (pt 0 0) ^ 2 = 1 := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp only [A,B,C,D] <;> rw [dsq] <;> nlinarith
    have hn : 0 ≤ dist x (pt 0 0) := dist_nonneg
    nlinarith
  · rintro ⟨m,Y,hY,p,he,hp'⟩
    let i : S := ⟨A,by simp [S]⟩
    let j : S := ⟨B,by simp [S]⟩
    let k : S := ⟨C,by simp [S]⟩
    let l : S := ⟨D,by simp [S]⟩
    have dst (u v : S) : dist (p u) (p v) = dist u.val v.val :=
      (congruent_iff_dist_eq.mp he u v).symm
    apply obstruction hY (hp' i) (hp' j) (hp' k) (hp' l) a t htr prod
    all_goals rw [dst]; dsimp only [i,j,k,l,A,B,C,D]; rw [dsq]; nlinarith

#print axioms dsq
#print axioms circle_obstruction

end Kite
