/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/96.lean
External proof dependency https://github.com/lkruer/erdos-96-97-proof/tree/90fd28e53183f44ae8271b8e71590ed18eb1c28b
-/
import Erdos9697Complete

namespace Archive96

open Filter Asymptotics
open EuclideanGeometry
open scoped EuclideanGeometry

noncomputable def convexUnitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n) (_ : ConvexIndep points)}

noncomputable def maxConvexUnitDistances (n : ℕ) : ℕ :=
  sSup (convexUnitDistanceCounts n)

theorem refutation :
    ¬ ((fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)) :=
  Proof.erdos_96_false

#print axioms refutation

end Archive96
