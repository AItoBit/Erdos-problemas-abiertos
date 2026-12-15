/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/174.lean
External proof dependency https://github.com/miraleung/formal-conjectures-proofs/tree/e9d5fe02a609187db84fd7e2d27c0199b09d4fd0/erdos-174
-/
import Solution

namespace Archive174

def Ramsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

theorem refutation :
    ¬ ∀ {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))),
      A.Finite → EuclideanGeometry.Cospherical A → Ramsey A :=
  Erdos174.erdos_174.variants.graham

theorem counterexample :
    ∃ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))),
      A.Finite ∧ EuclideanGeometry.Cospherical A ∧ ¬ Ramsey A := by
  by_contra h
  apply refutation
  intro n A hf hc
  by_contra hr
  exact h ⟨n,A,hf,hc,hr⟩

#print axioms refutation
#print axioms counterexample

end Archive174
