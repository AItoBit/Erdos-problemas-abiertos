# Erdős Problem 174: Euclidean Ramsey classification and the LRW refutation

This package adapts OpenAI's classification of finite Euclidean Ramsey configurations (Theorem 1.1) to the exact finite-set statement of Formal Conjectures PR #10580. It also checks the negation of the universally quantified Leader–Russell–Walters equivalence, using OpenAI's circle result (Corollaries 7.4–7.5) and the cyclic kite obstruction of Leader, Russell and Walters (2011, Corollary 2). It does not claim either result as new mathematics, does not negate the sufficiency direction separately, and does not address the separate Graham variant.

The first proof labels the finite set, transfers the indexed Ramsey theorem, and uses the field criterion on a congruent full-span representative. The second checks a four-point set on a circle that is Ramsey but cannot embed in a finite transitive set.

Source versions:
- [Formal Conjectures PR #10580 statement](https://github.com/AItoBit/formal-conjectures/blob/a1ea56f4306996fa91a55db3b4c080986bda7e48/FormalConjectures/ErdosProblems/174.lean)
- [OpenAI EuclideanRamsey Lean development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Combinatorics/EuclideanRamsey): proof of the indexed theorem and circle theorem, vendored under Apache-2.0 with module and compatibility edits.
- [AItoBit transfer and kite Lean checks](https://github.com/AItoBit/Erdos-problemas-abiertos/tree/32bef391365e4dd2e6fcf0ccf78fdb1e7352968f): exact finite-set adapters and the non-subtransitivity check, used with attribution.
- [Leader, Russell and Walters (2011)](https://arxiv.org/abs/1012.5468), Corollary 2.

The Challenge targets are the classification and the outer universal negation. Both Solution declarations compile on Lean v4.35.0-rc2 with Mathlib at commit 065356127b1dc0016f66b7283ce0ce2c4055aa55 and depend only on propext, Classical.choice and Quot.sound. Local verification does not imply Palomar registration.
