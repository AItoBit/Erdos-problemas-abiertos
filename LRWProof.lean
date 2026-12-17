/- Negation of the universal statement in Formal Conjectures, Apache 2.0.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/174.lean
For the positive circle theorem, see OpenAI, Corollary 7.4.
For the obstruction, see Leader, Russell and Walters (2011), Corollary 2. -/
module
public import OAI.Combinatorics.EuclideanRamsey.Circle
public import ErdosResearch.Kite
public import Adapter

@[expose] public section

namespace Archive174LRW

open Archive174Set Kite

theorem counterexample :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ IsRamsey S ∧ ¬ IsSubtransitive S := by
  classical
  obtain ⟨S,hf,⟨x,hx⟩,hsize,hs,hno⟩ := circle_obstruction
  refine ⟨S,hf,?_,hno⟩
  let _ := hf.fintype
  let e := (Fintype.equivFin S).symm
  apply (indexed_iff e).mpr
  apply OAI.EuclideanRamsey.CircleConsequence.at_most_five_circle_points_ramsey
  · exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  · rw [Set.fintypeCard_eq_ncard]
    omega
  · exact fun _ _ he => e.injective (Subtype.ext he)
  · exact ⟨pt 0 0,1,fun i => hs _ (e i).property⟩

theorem refutation :
    ¬ ∀ {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))), A.Finite →
      (IsRamsey A ↔ IsSubtransitive A) := by
  obtain ⟨S,hf,hr,hno⟩ := counterexample
  exact fun h => hno ((h S hf).mp hr)

#print axioms counterexample
#print axioms refutation

end Archive174LRW
