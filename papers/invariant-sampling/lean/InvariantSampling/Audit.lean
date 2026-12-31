import InvariantSampling.Choices
import InvariantSampling.BinaryExample

/-! Positive instances, false variants, and the dependencies of the main results.
For a complete kernel replay, see the command in the README. -/

open InvariantSampling MeasureTheory Finset

namespace InvariantSampling.Audit

/-- Finite groups satisfy the hypotheses of Theorem A even with stabilizers. -/
theorem finite_group (G : Type) [Group G] [Fintype G] : Choices.RightFolner G := by
  classical
  intro T m
  refine ⟨univ, univ_nonempty, ?_⟩
  intro t _
  have h : Choices.shift univ t = univ := by
    refine eq_univ_of_forall fun a => mem_image.mpr ⟨a*t⁻¹, mem_univ _, ?_⟩
    simp
  simp [Choices.boundary, h]

example : Choices.Hyperfinite Unit Unit ↔ Choices.Solvable Unit Unit :=
  Choices.theoremA (finite_group Unit)

/-- If the allowed fraction is one, even the one-point problem can forbid everything. -/
example : ¬ (∀ d : ℕ, 0 < d → ∀ W : Finset (Fin d),
    1 * W.card ≤ d → ∃ a, a ∉ W) := by
  intro h
  obtain ⟨a, ha⟩ := h 1 (by decide) univ (by simp)
  exact ha (mem_univ a)

private def trivial : Setoid Unit := ⊤

private def listing : Enumeration trivial where
  T _ := id
  meas _ := measurable_id
  covers x y := by cases x; cases y; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial.refl _⟩

private theorem selected : Menus.Smooth trivial :=
  ⟨id, measurable_id, trivial.refl, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem ge : Menus.GlimmEffros trivial := fun h => (h selected).elim

example : List.TFAE [Classifiable trivial, Menus.Answers trivial,
    Menus.MenusWork trivial (fun _ => 1)] :=
  theoremB listing ge _ (fun _ => Nat.zero_lt_succ _)

private theorem amenable : ∃ r : Rows trivial, Witness r := by
  refine ⟨points trivial, fun x y _ => ?_⟩
  cases x; cases y
  have hz (j : ℕ) : variation ((points trivial).p j ()) ((points trivial).p j ()) = 0 :=
    le_antisymm (variation_le fun _ _ => by simp) (variation_range _ _).1
  simp only [hz]
  exact tendsto_const_nhds

example (L : IntervalLoss) : ∀ r : Rows trivial, Witness r → RandomSuccess r L.extend :=
  (theoremC_interval listing ge amenable L).mp ((smooth_iff ge).mpr selected)

/-- A concrete failure of the existential version, with no dichotomy assumption. -/
example : (∃ r : Rows Binary.E, Witness r ∧ ∀ L : Loss, RandomSuccess r L) ∧
    ¬ Classifiable Binary.E := Binary.one_witness_is_insufficient

end InvariantSampling.Audit

#print axioms InvariantSampling.Choices.lemma1
#print axioms InvariantSampling.Choices.theoremA
#print axioms InvariantSampling.theoremB
#print axioms InvariantSampling.Menus.no_bound
#print axioms InvariantSampling.bounded_criterion
#print axioms InvariantSampling.variation_eq_class_sum
#print axioms InvariantSampling.measurable_iff_entries
#print axioms InvariantSampling.tightness_iff
#print axioms InvariantSampling.measurable_success
#print axioms InvariantSampling.delayed_witness
#print axioms InvariantSampling.average_separation
#print axioms InvariantSampling.theoremC
#print axioms InvariantSampling.theoremC_interval
#print axioms InvariantSampling.theoremC_uniform
#print axioms InvariantSampling.Binary.no_bound
#print axioms InvariantSampling.Binary.no_menus
#print axioms InvariantSampling.Binary.one_witness_is_insufficient
#print axioms InvariantSampling.Binary.hard_rows
#print axioms InvariantSampling.FiniteExhaustion.local_selection_not_tight
