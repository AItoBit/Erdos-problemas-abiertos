import Mathlib

/-!
# Labelled graph counts and complement duality

The first result gives the lower bound matching the exponent proposed in
Erdős 59 for a graph with an edge. The second transfers any induced-subgraph
lower bound in Erdős 61 to the complementary forbidden graph.
-/

open Filter SimpleGraph

namespace Erdos59Counts

/-- Count labelled graphs without a copy of the given (ordinary) subgraph. -/
noncomputable def numFree {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) : ℕ :=
  {G : SimpleGraph (Fin n) | H.Free G}.ncard

/-- Each subset of the edges of an extremal graph gives a distinct free graph. -/
theorem two_pow_extremalNumber_le_numFree {k : ℕ} {H : SimpleGraph (Fin k)}
    (hH : H ≠ ⊥) (n : ℕ) : 2 ^ extremalNumber n H ≤ numFree H n := by
  classical
  obtain ⟨G, d, hG⟩ := exists_isExtremal_free (V := Fin n) hH
  let _ : DecidableRel G.Adj := d
  have hc : G.edgeSet.ncard = extremalNumber n H := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free hG
  have left : ∀ s : Set (Sym2 (Fin n)), s ⊆ G.edgeSet → (fromEdgeSet s).edgeSet = s := by
    intro s hs
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ h => h.1)
      (fun _ h => ⟨h, G.edgeSet_subset_compl_diagSet (hs h)⟩)
  unfold numFree
  rw [← hc, ← Set.ncard_powerset G.edgeSet (Set.toFinite _)]
  refine Set.ncard_le_ncard_of_injOn fromEdgeSet ?_ ?_ (Set.toFinite _)
  · intro s hs
    have hle : fromEdgeSet s ≤ G := edgeSet_subset_edgeSet.mp ((left s hs).subset.trans hs)
    exact fun h => hG.prop (h.trans (IsContained.of_le hle))
  · intro s hs t ht he
    exact (left s hs).symm.trans ((congrArg SimpleGraph.edgeSet he).trans (left t ht))



/-- The lower-bound predicate for induced-subgraph exclusion. -/
def lowerBound {α : Type*} (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/-- Complementing the forbidden graph preserves the same function and threshold. -/
theorem lowerBound_compl {α : Type*} {H : SimpleGraph α} {f : ℕ → ℝ}
    (h : lowerBound H f) : lowerBound Hᶜ f := by
  unfold lowerBound at h ⊢
  filter_upwards [h] with n hn
  intro G hG
  have hnG : ¬∃ g : α ↪ Fin n, H = Gᶜ.comap g := by
    rintro ⟨g, hg⟩
    have he : Gᶜ.comap g = (G.comap g)ᶜ := by
      ext x y
      simp only [comap_adj, compl_adj, g.injective.ne_iff]
    exact hG ⟨g, by rw [hg, he, compl_compl]⟩
  simpa only [indepNum_compl, cliqueNum_compl] using (hn Gᶜ hnG).symm


#print axioms Erdos59Counts.two_pow_extremalNumber_le_numFree
#print axioms Erdos59Counts.lowerBound_compl
end Erdos59Counts
