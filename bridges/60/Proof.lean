/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/60.lean
External proof dependency https://github.com/miraleung/formal-conjectures-proofs/tree/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-60
-/
import Solution

namespace Archive60

open SimpleGraph Filter

theorem refutation :
    ¬ (∃ c : ℝ, c > 0 ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (extremalNumber n (cycleGraph 4) < G.edgeFinset.card) →
          (c * Real.sqrt (n : ℝ) ≤
            ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℝ))) :=
  Erdos60.erdos_60

#print axioms refutation

end Archive60
