import Mathlib

/-!
Geometric ingredient for Erdős problem 91. A family of deletions with
equal squared-distance energy has size at most twice the number of
distinct nonzero distances plus one. Coordinates are Cartesian pairs.
-/

namespace Erdos91

abbrev Point := ℝ × ℝ

noncomputable def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

noncomputable def proj (o p x : Point) : ℝ :=
  (p.1 - o.1) * (x.1 - o.1) + (p.2 - o.2) * (x.2 - o.2)

noncomputable def area (o p x : Point) : ℝ :=
  (p.1 - o.1) * (x.2 - o.2) - (p.2 - o.2) * (x.1 - o.1)

noncomputable def side (o p x : Point) : Bool :=
  if 0 ≤ area o p x then true else false

noncomputable def rowEnergy (S : Finset Point) (x : Point) : ℝ :=
  ∑ z ∈ S, sqDist x z

noncomputable def center (S : Finset Point) : Point :=
  ((∑ z ∈ S, z.1) / S.card, (∑ z ∈ S, z.2) / S.card)

/-- A zero squared Euclidean distance identifies the two points. -/
lemma eq_of_sqDist_zero {p q : Point} (h : sqDist p q = 0) : p = q := by
  unfold sqDist at h
  apply Prod.ext <;> nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

/-- Equal row energies put points on the same circle about the centroid. -/
lemma energy_circle {S : Finset Point} (hS : S.Nonempty) {x y : Point}
    (h : rowEnergy S x = rowEnergy S y) :
    sqDist (center S) x = sqDist (center S) y := by
  have hc : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have he : rowEnergy S x - rowEnergy S y = 0 := sub_eq_zero.mpr h
  have hs (z : Point) :
      sqDist x z - sqDist y z =
        (x.1^2 + x.2^2 - y.1^2 - y.2^2) -
          (2 * (x.1 - y.1)) * z.1 - (2 * (x.2 - y.2)) * z.2 := by
    unfold sqDist
    ring
  unfold rowEnergy at he
  rw [← Finset.sum_sub_distrib] at he
  simp_rw [hs] at he
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at he
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show (S.card : ℝ) *
    (sqDist (center S) x - sqDist (center S) y) = 0 from ?_)).resolve_left hc
  rw [← he]
  simp only [sqDist, center]
  field_simp
  <;> ring

/-- Distances to two different centres and the side of their line determine a point. -/
lemma two_centers {o p x y : Point} (hop : o ≠ p)
    (ho : sqDist o x = sqDist o y) (hp : sqDist p x = sqDist p y)
    (hs : side o p x = side o p y) : x = y := by
  have hproj : proj o p x = proj o p y := by
    unfold sqDist at ho hp
    unfold proj
    linear_combination ho / 2 - hp / 2
  have lag (z : Point) :
      (proj o p z)^2 + (area o p z)^2 = sqDist o p * sqDist o z := by
    unfold proj area sqDist
    ring
  have hlag := lag x
  rw [ho, hproj] at hlag
  have hmul : (area o p x - area o p y) * (area o p x + area o p y) = 0 := by
    nlinarith [lag y]
  have ha : area o p x = area o p y := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · unfold side at hs
      split_ifs at hs <;> first | contradiction | linarith
  have hzero : sqDist o p * sqDist x y = 0 := by
    calc
      _ = (proj o p x - proj o p y)^2 + (area o p x - area o p y)^2 := by
        unfold proj area sqDist
        ring
      _ = 0 := by rw [hproj, ha]; ring
  rcases mul_eq_zero.mp hzero with h | h
  · exact (hop (eq_of_sqDist_zero h)).elim
  · exact eq_of_sqDist_zero h

/-- Bound the size of any equal-energy class in a planar set. Here D contains
all positive squared distances among distinct members of the class. -/
theorem equal_energy_card (S T : Finset Point) (D : Finset ℝ) (sub : T ⊆ S)
    (distances : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → sqDist p q ∈ D)
    (equal : ∀ p ∈ T, ∀ q ∈ T, rowEnergy S p = rowEnergy S q) :
    T.card ≤ 2 * D.card + 1 := by
  classical
  by_cases hex : ∃ p ∈ T, center S ≠ p
  · obtain ⟨p, hp, hop⟩ := hex
    have hS : S.Nonempty := ⟨p, sub hp⟩
    let f : Point → ℝ × Bool := fun x => (sqDist p x, side (center S) p x)
    have hbound : (T.erase p).card ≤ (D ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        obtain ⟨hxp, hxt⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_product.mpr ⟨distances p hp x hxt (Ne.symm hxp), Finset.mem_univ _⟩
      · intro x hx y hy hxy
        have hxt := (Finset.mem_erase.mp hx).2
        have hyt := (Finset.mem_erase.mp hy).2
        exact two_centers hop (energy_circle hS (equal x hxt y hyt))
          (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Finset.card_erase_of_mem hp] at hbound
    omega
  · have hsub : T ⊆ {center S} := by
      intro p hp
      exact Finset.mem_singleton.mpr (by
        by_contra hne
        exact hex ⟨p, hp, Ne.symm hne⟩)
    have h := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h
    omega

#print axioms Erdos91.eq_of_sqDist_zero
#print axioms Erdos91.energy_circle
#print axioms Erdos91.two_centers
#print axioms Erdos91.equal_energy_card

end Erdos91
