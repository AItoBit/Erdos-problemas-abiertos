/-
The statement is adapted from Formal Conjectures, Apache 2.0, copyright 2026
The Formal Conjectures Authors. See ../../LICENSE and the attribution below.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/70.lean
External proof dependency https://github.com/linrock/math-proofs/tree/2b6531b7186fe5c7663cc5580852d309a37b63b4/erdos-70
-/
import Solution

namespace Archive70

open Cardinal Ordinal
open scoped Cardinal

def OrdinalCardinalRamsey3 (α β : Ordinal.{0}) (c : Cardinal.{0}) : Prop :=
  -- For any partition of 3-element subsets into red and blue:
  ∀ (isRed : α.ToType → α.ToType → α.ToType → Prop),
    -- The colouring is well-defined on *unordered* triples of distinct elements:
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (isRed x y z ↔ isRed y x z) ∧ (isRed x y z ↔ isRed x z y)) →
    -- either there is a red-monochromatic subset of order type β
    (∃ s : Set α.ToType, typeLT s = β ∧ s.Triplewise isRed) ∨
    -- or there is a blue-monochromatic subset of cardinality c
    (∃ s : Set α.ToType, #s = c ∧ s.Triplewise (fun x y z ↦ ¬ isRed x y z))

theorem four :
    ¬ OrdinalCardinalRamsey3 (𝔠).ord (Cardinal.aleph 1).ord 4 :=
  Erdos70.Palomar.not_ordinalCardinalRamsey3_continuum_aleph1_four

theorem refutation :
    ¬ (∀ n : ℕ, 2 ≤ n →
        OrdinalCardinalRamsey3 (𝔠).ord (Cardinal.aleph 1).ord n) :=
  fun h => four (h 4 (by decide))

#print axioms four
#print axioms refutation

end Archive70
