import Mathlib

/-!
# Finite obstructions and extensions for Erdős 41 and 44

The statement of `TripleUnique` specializes the multiset convention of
Formal Conjectures, Erdős 41, to natural numbers and three terms.
Only finite steps of the arguments are formalized here.
-/

namespace SidonResearch

/-- Sums of three terms, allowing repetitions, determine their multiset. -/
def TripleUnique (A : Set ℕ) : Prop :=
  ∀ I J : Multiset ℕ, (∀ i ∈ I, i ∈ A) → (∀ j ∈ J, j ∈ A) →
    I.card = 3 → J.card = 3 → I.sum = J.sum → I = J

/-- A positive gap z - x - y fixes the whole triple once x ≤ y. -/
theorem signed_injective {A : Set ℕ} (h : TripleUnique A)
    {x y z u v w : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hxy : x ≤ y) (huv : u ≤ v) (hz' : x + y < z) (hw' : u + v < w)
    (he : z - (x + y) = w - (u + v)) : x = u ∧ y = v ∧ z = w := by
  have H : x ::ₘ y ::ₘ w ::ₘ (0 : Multiset ℕ) = u ::ₘ v ::ₘ z ::ₘ (0 : Multiset ℕ) := by
    refine h _ _ ?_ ?_ (by simp) (by simp) ?_
    · intro a ha
      simp only [Multiset.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      · exact hx
      · exact hy
      · exact hw
      · simp at ha
    · intro a ha
      simp only [Multiset.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      · exact hu
      · exact hv
      · exact hz
      · simp at ha
    · simp only [Multiset.sum_cons, Multiset.sum_zero]
      omega
  have h₁ : z ∈ x ::ₘ y ::ₘ w ::ₘ (0 : Multiset ℕ) := by rw [H]; simp
  have h₂ : x ∈ u ::ₘ v ::ₘ z ::ₘ (0 : Multiset ℕ) := by rw [← H]; simp
  have h₃ : u ∈ x ::ₘ y ::ₘ w ::ₘ (0 : Multiset ℕ) := by rw [H]; simp
  simp at h₁ h₂ h₃
  omega

/-- Every collection of such triples with gap in [1,X] has size at most X. -/
theorem signed_capacity {A : Set ℕ} (h : TripleUnique A)
    (T : Finset (ℕ × ℕ × ℕ)) (X : ℕ)
    (ht : ∀ p ∈ T, p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A ∧
      p.1 ≤ p.2.1 ∧ p.1 + p.2.1 < p.2.2 ∧ p.2.2 ≤ p.1 + p.2.1 + X) :
    T.card ≤ X := by
  have H : T.card ≤ (Finset.Icc 1 X).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2.2 - (p.1 + p.2.1)) ?_ ?_
    · rintro ⟨x, y, z⟩ hp
      obtain ⟨_, _, _, _, hl, hu⟩ := ht (x, y, z) hp
      simp only [Finset.mem_coe, Finset.mem_Icc]
      simp only at hl hu
      omega
    · rintro ⟨x, y, z⟩ hp ⟨u, v, w⟩ hq he
      obtain ⟨hx, hy, hz, hxy, hz', _⟩ := ht (x, y, z) hp
      obtain ⟨hu, hv, hw, huv, hw', _⟩ := ht (u, v, w) hq
      obtain ⟨rfl, rfl, rfl⟩ := signed_injective h hx hy hz hu hv hw hxy huv hz' hw' he
      rfl
  simpa using H

/-- The order of the two terms in a sum is immaterial. -/
def UniquePairs (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- After the two kinds of mixed collisions are removed, the union is Sidon. -/
theorem join_blocks {A B : Set ℕ} {N : ℕ} (hA : UniquePairs A) (hB : UniquePairs B)
    (small : ∀ a ∈ A, a ≤ N) (large : ∀ b ∈ B, 2 * N < b)
    (hm : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
      a + b = c + d → a = c ∧ b = d)
    (hn : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b ≠ c + d) :
    UniquePairs (A ∪ B) := by
  intro a ha b hb c hc d hd he
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact hA a ha b hb c hc d hd he
  · have h₁ := small a ha; have h₂ := small b hb; have h₃ := large d hd; omega
  · have h₁ := small a ha; have h₂ := small b hb; have h₃ := large c hc; omega
  · have h₁ := small a ha; have h₂ := small b hb; have h₃ := large c hc; omega
  · have h₁ := small c hc; have h₂ := small d hd; have h₃ := large b hb; omega
  · exact Or.inl (hm a ha b hb c hc d hd he)
  · exact Or.inr (hm a ha b hb d hd c hc (by omega))
  · exact (hn a ha b hb c hc d hd he).elim
  · have h₁ := small c hc; have h₂ := small d hd; have h₃ := large a ha; omega
  · obtain ⟨h₁, h₂⟩ := hm b hb a ha c hc d hd (by omega)
    exact Or.inr ⟨h₂, h₁⟩
  · obtain ⟨h₁, h₂⟩ := hm b hb a ha d hd c hc (by omega)
    exact Or.inl ⟨h₂, h₁⟩
  · exact (hn b hb a ha c hc d hd (by omega)).elim
  · have h₁ := small c hc; have h₂ := small d hd; have h₃ := large a ha; omega
  · exact (hn c hc d hd a ha b hb he.symm).elim
  · exact (hn d hd c hc a ha b hb (by omega)).elim
  · exact hB a ha b hb c hc d hd he

/-- Substituting u = 1/(16 k) shows the extension coefficient exceeds 1/√2. -/
theorem ratio_gain {u : ℝ} (hu : 0 < u) (hub : u ≤ 1 / 16) :
    1 / Real.sqrt 2 < (1 - u) / Real.sqrt (2 - 8 * u) := by
  have hp : 0 < (2 : ℝ) - 8 * u := by linarith
  apply (div_lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hp)).2
  rw [one_mul]
  have hsq : Real.sqrt (2 - 8 * u) ^ 2 < ((1 - u) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg u]
  have hnn : 0 ≤ (1 - u) * Real.sqrt 2 := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  by_contra! hle
  nlinarith [mul_self_le_mul_self hnn hle]

end SidonResearch

#print axioms SidonResearch.signed_injective
#print axioms SidonResearch.signed_capacity
#print axioms SidonResearch.join_blocks
#print axioms SidonResearch.ratio_gain
