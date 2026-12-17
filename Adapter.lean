/- Set statement adapted from Formal Conjectures, Apache 2.0, copyright The Formal Conjectures Authors.
https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/174.lean
The algebraic predicate and classification are by OpenAI, see research/174.md. -/
module
public import OAI.Combinatorics.EuclideanRamsey.Model
public import Mathlib.Topology.MetricSpace.Congruence

@[expose] public section

namespace Archive174Set

open OAI.EuclideanRamsey

def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      _root_.Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

def points {n s : ℕ} {A : Set (Space n)} (e : Fin s ≃ A) : Fin s → Space n :=
  fun i => (e i).val

def answer (n : ℕ) : Set (Set (Space n)) :=
  {A | ∃ s : ℕ, ∃ e : Fin s ≃ A, s = 0 ∨ s = 1 ∨
    ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → Space d, Function.Injective b ∧
      OAI.EuclideanRamsey.Congruent (points e) b ∧ affineSpan ℝ (Set.range b) = ⊤ ∧
      FieldCriterion b}

theorem indexed_iff {n s : ℕ} {A : Set (Space n)} (e : Fin s ≃ A) :
    IsRamsey A ↔ Ramsey (points e) := by
  constructor
  · rintro ⟨_,h⟩ r hr
    obtain ⟨d,hd⟩ := h r (by omega)
    by_cases hz : d = 0
    · subst d
      refine ⟨1, le_rfl, ?_⟩
      intro c
      obtain ⟨p,hp,_⟩ := hd (fun _ => c 0)
      refine ⟨fun _ => 0, ?_, c 0, fun _ => rfl⟩
      intro i j
      have hzero : p (e i) = p (e j) := by
        ext t
        exact Fin.elim0 t
      have he := (congruent_iff_dist_eq.mp hp (e i) (e j)).symm
      rw [hzero,dist_self] at he
      rw [dist_self]
      exact he
    · refine ⟨d, by omega, ?_⟩
      intro c
      obtain ⟨p,hp,k,hk⟩ := hd c
      exact ⟨fun i => p (e i), fun i j => (congruent_iff_dist_eq.mp hp (e i) (e j)).symm,
        k, fun i => hk (e i)⟩
  · intro h
    refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ e), ?_⟩
    intro k hk
    by_cases ho : k = 1
    · subst k
      exact ⟨n, fun _ => ⟨fun a => a.val, congruent_iff_dist_eq.mpr (fun _ _ => rfl),
        0, fun _ => Subsingleton.elim _ _⟩⟩
    obtain ⟨d,_,hd⟩ := h k (by omega)
    refine ⟨d, ?_⟩
    intro c
    obtain ⟨b,hb,i,hi⟩ := hd c
    refine ⟨fun a => b (e.symm a), congruent_iff_dist_eq.mpr ?_, i, fun a => hi (e.symm a)⟩
    intro a z
    simpa only [points, Equiv.apply_symm_apply] using (hb (e.symm a) (e.symm z)).symm

/-- This type matches the nonempty classification in the upstream Main module. -/
def IndexedTheorem : Prop :=
  ∀ {s n : ℕ} (a : Fin s → Space n), 0 < s → Function.Injective a →
    (Ramsey a ↔ s = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → Space d,
      Function.Injective b ∧ OAI.EuclideanRamsey.Congruent a b ∧
      affineSpan ℝ (Set.range b) = ⊤ ∧ FieldCriterion b)

theorem transfer (classify : IndexedTheorem) (n : ℕ) :
    {A : Set (Space n) | IsRamsey A} = answer n := by
  classical
  ext A
  change IsRamsey A ↔ ∃ s : ℕ, ∃ e : Fin s ≃ A, s = 0 ∨ s = 1 ∨
    ∃ d : ℕ, 1 ≤ d ∧ ∃ b : Fin s → Space d, Function.Injective b ∧
      OAI.EuclideanRamsey.Congruent (points e) b ∧ affineSpan ℝ (Set.range b) = ⊤ ∧
      FieldCriterion b
  have inj {s : ℕ} (e : Fin s ≃ A) : Function.Injective (points e) :=
    fun _ _ he => e.injective (Subtype.ext he)
  constructor
  · intro h
    let _ := h.1.fintype
    let e := (Fintype.equivFin A).symm
    refine ⟨Fintype.card A,e,?_⟩
    by_cases hz : Fintype.card A = 0
    · exact Or.inl hz
    · exact Or.inr ((classify (points e) (by omega) (inj e)).mp ((indexed_iff e).mp h))
  · rintro ⟨s,e,h⟩
    apply (indexed_iff e).mpr
    by_cases hz : s = 0
    · subst s
      intro r hr
      exact ⟨1,le_rfl,fun c => ⟨fun _ => 0,fun i => Fin.elim0 i,c 0,fun i => Fin.elim0 i⟩⟩
    · exact (classify (points e) (by omega) (inj e)).mpr (h.resolve_left hz)

#print axioms indexed_iff
#print axioms transfer

end Archive174Set
