import ErdosResearch.Sidon

/-! A two-step Sidon bound and the rational obstruction from the density interval. -/

namespace ErdosWindow

open SidonResearch

/-- An upper bound for all Sidon subsets of an interval, in the unordered-pair convention. -/
def SidonBound (N m : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → UniquePairs (A : Set ℕ) → A.card ≤ m

lemma shift_bound {N m d : ℕ} (hm : SidonBound N m) (A : Finset ℕ)
    (hs : UniquePairs (A : Set ℕ)) (hw : ∀ a ∈ A, d < a ∧ a ≤ N + d) : A.card ≤ m := by
  let f : ℕ → ℕ := fun a => a - d
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro x hx y hy he
    have hdx := (hw x hx).1
    have hdy := (hw y hy).1
    dsimp [f] at he
    omega
  rw [← Finset.card_image_of_injOn inj]
  apply hm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := hw x hx
    simp only [Finset.mem_Icc, f]
    omega
  · intro a ha b hb c hc e he h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp he
    have hx' := hw x hx
    have hy' := hw y hy
    have hz' := hw z hz
    have hw'' := hw w hw'
    dsimp [f] at h
    rcases hs x hx y hy z hz w hw' (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

/-- The first two and last two points cannot both occur, as the unit difference repeats. -/
theorem sidon_two {N m : ℕ} (hn : 1 ≤ N) (hm : SidonBound N m) : SidonBound (N+2) (m+1) := by
  intro A hA hs
  have trim (r d : ℕ) (hw : ∀ a ∈ A, a ≠ r → d < a ∧ a ≤ N+d) : A.card ≤ m+1 := by
    have sub : A.erase r ⊆ A := Finset.erase_subset _ _
    have ht : UniquePairs (↑(A.erase r) : Set ℕ) := by
      intro a ha b hb c hc e he
      exact hs a (sub ha) b (sub hb) c (sub hc) e (sub he)
    have hbound := shift_bound (d := d) hm (A.erase r) ht (by
      intro a ha
      exact hw a (sub ha) (Finset.mem_erase.mp ha).1)
    by_cases hr : r ∈ A
    · rw [Finset.card_erase_of_mem hr] at hbound
      omega
    · rw [Finset.erase_eq_of_notMem hr] at hbound
      omega
  by_cases h₁ : 1 ∈ A
  · by_cases h₂ : 2 ∈ A
    · by_cases h₃ : N+1 ∈ A
      · have h₄ : N+2 ∉ A := by
          intro h
          have := hs 1 h₁ (N+2) h 2 h₂ (N+1) h₃ (by omega)
          omega
        apply trim (N+1) 0
        intro a ha hr
        have := Finset.mem_Icc.mp (hA ha)
        have hne : a ≠ N+2 := fun e => h₄ (e ▸ ha)
        omega
      · apply trim (N+2) 0
        intro a ha hr
        have := Finset.mem_Icc.mp (hA ha)
        have hne : a ≠ N+1 := fun e => h₃ (e ▸ ha)
        omega
    · apply trim 1 2
      intro a ha hr
      have := Finset.mem_Icc.mp (hA ha)
      have hne : a ≠ 2 := fun e => h₂ (e ▸ ha)
      omega
  · apply trim 2 2
    intro a ha hr
    have := Finset.mem_Icc.mp (hA ha)
    have hne : a ≠ 1 := fun e => h₁ (e ▸ ha)
    omega

/-- Adjacent Farey fractions around the computed interval for Erdős 168.
The interval premise is checked separately by the exact arithmetic program. -/
theorem denominator_168 {p q : ℕ}
    (hl : 205849 * q < 257001 * p) (hu : 119492 * p < 95709 * q) :
    376493 ≤ q := by
  have h₁ : 205849 * q + 1 ≤ 257001 * p := hl
  have h₂ : 119492 * p + 1 ≤ 95709 * q := hu
  linarith only [h₁,h₂]

#print axioms shift_bound
#print axioms sidon_two
#print axioms denominator_168

end ErdosWindow
