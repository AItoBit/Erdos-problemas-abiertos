/- Adapted from Formal Conjectures, Apache 2.0, copyright The Formal Conjectures Authors.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/155.lean -/
import FormalConjectures.ErdosProblems.«155»

namespace Archive155

open Erdos155

/-- The two-step case holds for every positive interval length. Having both endpoint
pairs would give two occurrences of the same positive difference. -/
theorem two_steps (N : ℕ) (hN : 1 ≤ N) : F (N + 2) ≤ F N + 1 := by
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hs⟩ := Finset.mem_filter.mp hA
  have limits (a) (ha : a ∈ A) := Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub ha)
  obtain ⟨r,d,hw⟩ : ∃ r d : ℕ, ∀ a ∈ A, a ≠ r → d < a ∧ a ≤ N + d := by
    by_cases h₁ : 1 ∈ A
    · by_cases h₂ : 2 ∈ A
      · by_cases h₃ : N+1 ∈ A
        · have h₄ : N+2 ∉ A := by
            intro h
            have := hs 1 h₁ 2 h₂ (N+2) h (N+1) h₃ (by omega)
            omega
          exact ⟨N+1, 0, fun a ha hr => by have := limits a ha; grind⟩
        · exact ⟨N+2, 0, fun a ha hr => by have := limits a ha; grind⟩
      · exact ⟨1, 2, fun a ha hr => by have := limits a ha; grind⟩
    · exact ⟨2, 2, fun a ha hr => by have := limits a ha; grind⟩
  let f := fun a : ℕ => a - d
  have win (x) (hx : x ∈ A.erase r) := hw x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1
  have inj : Set.InjOn f (↑(A.erase r) : Set ℕ) := by
    intro x hx y hy he
    have h₁ := win x hx
    have h₂ := win y hy
    dsimp [f] at he
    omega
  have hb : (A.erase r).card ≤ F N := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.le_sup
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      have := win x hx
      simp only [Finset.mem_Icc, f]
      omega
    · intro a ha b hb c hc e he h
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, f] at ha hb hc he
      obtain ⟨x,⟨xr,hx⟩,rfl⟩ := ha
      obtain ⟨y,⟨yr,hy⟩,rfl⟩ := hb
      obtain ⟨z,⟨zr,hz⟩,rfl⟩ := hc
      obtain ⟨w,⟨wr,hw'⟩,rfl⟩ := he
      have eq : x + z = y + w := by
        have h₁ := hw x hx xr
        have h₂ := hw y hy yr
        have h₃ := hw z hz zr
        have h₄ := hw w hw' wr
        omega
      rcases hs x hx y hy z hz w hw' eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  by_cases hr : r ∈ A
  · rw [Finset.card_erase_of_mem hr] at hb
    omega
  · rw [Finset.erase_eq_of_notMem hr] at hb
    omega

#print axioms two_steps

end Archive155
