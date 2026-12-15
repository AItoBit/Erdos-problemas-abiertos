import Mathlib

/-!
# Reducing the number of intervals in Erdős 288

The statement modeled here comes from the Erdős archive. The main question remains separate.
-/

namespace IntegralIntervals

/-- Ordered families of $k$ nonempty intervals whose reciprocal sums add to
a positive integer. This uses exactly the predicate of the $k$-interval variant. -/
def integralFamilies (k : ℕ) : Set (Fin k → ℕ+ × ℕ+) :=
  {I | ∀ j, (I j).1 ≤ (I j).2 ∧
    ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n}

/-- Padding with the singleton interval $[1,1]$ adds one to the sum. Deleting
the first interval then recovers the original ordered family. -/
theorem finite_of_succ {k : ℕ} (hk : 0 < k) (h : (integralFamilies (k + 1)).Finite) :
    (integralFamilies k).Finite := by
  apply (h.image (fun (J : Fin (k+1) → ℕ+ × ℕ+) (i : Fin k) ↦ J i.succ)).subset
  intro I hI
  obtain ⟨n, hn⟩ := (hI ⟨0, hk⟩).2
  refine ⟨Fin.cons (α := fun _ ↦ ℕ+ × ℕ+) (1, 1) I, ?_, ?_⟩
  · intro j
    constructor
    · cases j using Fin.cases with
      | zero => simp
      | succ i => simpa using (hI i).1
    · refine ⟨1 + n, ?_⟩
      simpa [Fin.sum_univ_succ] using hn
  · funext i
    simp

/-- Finiteness for some number of intervals greater than two is equivalent
to finiteness for three intervals. -/
theorem exists_gt_two_iff_three :
    (∃ k > 2, (integralFamilies k).Finite) ↔ (integralFamilies 3).Finite := by
  refine ⟨?_, fun h ↦ ⟨3, by decide, h⟩⟩
  rintro ⟨k, hk, h⟩
  change 3 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact ih (finite_of_succ (by omega) h)

#print axioms finite_of_succ
#print axioms exists_gt_two_iff_three

end IntegralIntervals
