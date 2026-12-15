/- Statement adapted from Formal Conjectures, Apache 2.0, copyright The Formal Conjectures Authors.
Proof by Ilia Pauzner, reproduced separately from
https://github.com/ilpauzner/formal-conjectures/blob/9f462120f7a12b6ebd0286a53bdbde1d7b4e3781/FormalConjectures/ErdosProblems/282.lean
-/
import Repro282

open Filter Erdos282

namespace Archive282

theorem refutation :
    ¬ ∀ x : ℚ, x ∈ Set.Ioo 0 1 → ∀ a d : ℕ, 1 < d →
      (x.den / x.den.gcd (a.gcd d)).gcd (d / a.gcd d) = 1 →
      greedyUnitFractionRem { n | n ≡ a [MOD d] } x =ᶠ[atTop] 0 :=
  erdos_282.variants.graham

#print axioms refutation

end Archive282
