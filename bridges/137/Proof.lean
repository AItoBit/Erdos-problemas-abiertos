/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/137.lean
External proof dependency https://github.com/saasom/erdos-137-multiple-powerful/tree/463cc5f8f5c81840a9ba51a5cba81ff0070f0eb1
-/
import Erdos137Multiple.Solution

namespace Archive137

open Filter Blocks

theorem multiple_powerful_factors (k : ℕ) : ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (_hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N :=
  Erdos137.erdos_137.variants.multiple_powerful_factors k

/-- The two estimates in the external proof cover offset zero too. -/
theorem eventually_not_powerful :
    ∀ᶠ k in atTop, ∀ m : ℕ, ¬ (block m k).Powerful := by
  filter_upwards [moderate 1, large 1] with k ha hb
  intro m hp
  have h : 1 ≤ (single (block m k)).card :=
    if h : (m+k)^2 < k^3 then ha m h else hb m (le_of_not_gt h)
  obtain ⟨P, hP, hp'⟩ := Blocks.finish h
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨hprime, hdvd, hsq⟩ := hp' p hmem
  exact hsq (hp p (Nat.mem_primeFactors.mpr
    ⟨hprime, hdvd, (Blocks.pos m k).ne'⟩))

/-- Only finitely many pairs (length, offset) can witness the main question. -/
theorem finite_candidates :
    {z : ℕ × ℕ | 3 ≤ z.1 ∧
      (∏ x ∈ Finset.Ioc z.2 (z.2 + z.1), x).Powerful}.Finite := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp eventually_not_powerful
  have hf : (⋃ k ∈ Set.Ico 3 K, Prod.mk k ''
      {m : ℕ | (∏ x ∈ Finset.Ioc m (m + k), x).Powerful}).Finite := by
    exact (Set.finite_Ico 3 K).biUnion fun k hk =>
      (Erdos137.fixed_length k hk.1).image (Prod.mk k)
  apply hf.subset
  rintro ⟨k, m⟩ ⟨hk, hm⟩
  have hlt : k < K := lt_of_not_ge fun h => hK k h m hm
  exact Set.mem_iUnion₂.mpr ⟨k, ⟨hk, hlt⟩, m, hm, rfl⟩

#print axioms multiple_powerful_factors
#print axioms eventually_not_powerful
#print axioms finite_candidates

end Archive137
