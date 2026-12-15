/- The statement comes from Formal Conjectures (Apache 2.0).
Adapted from timlantin, Open Math Agents PR #10603, with Claude Code.
The factorisation and identity for the two primes are due to Steve Fan.
https://github.com/lefttosolve2/open-math-agents/blob/f4f5b06e4fb237797ebfc55c52e8dd64e40471da/proofs/Erdos269.erdos_269.variants.rational.lean
-/
import Repro269

namespace Archive269

theorem refutation :
    ¬ ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → P.card ≥ 2 →
      ∃ (q : ℚ), (q : ℝ) = Erdos269.series (P : Set ℕ) := by
  intro h
  have h23 := h {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)
    (by decide)
  exact E269.not_rational h23

#print axioms refutation

end Archive269
