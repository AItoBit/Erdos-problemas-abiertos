/- Adapted from Formal Conjectures, Apache 2.0, copyright The Formal Conjectures Authors.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/74.lean -/
import FormalConjectures.ErdosProblems.«74»

open Erdos74 SimpleGraph

universe u

def Frozen74.Target : Prop := ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ (n : ℝ).sqrt
