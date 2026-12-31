import Paper10.Regular

/-!
# Paper 10. Why the regular application in Section 9 needs positive degree

The empty graph on a single point satisfies (1) and the odd-cut bound with degree zero.
It has no almost everywhere perfect matching and cannot satisfy (3).
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Paper10.ZeroDegree

abbrev X := Unit
def μ : Measure X := Measure.dirac ()
def G : SimpleGraph X := ⊥
def h (_ : ℕ) := (PartialEquiv.refl X).restr ∅

local instance prob : IsProbabilityMeasure μ := by unfold μ; infer_instance

theorem given : IsGivenBy G μ h where
  iso _ := (IsPartialIso.refl μ).restr MeasurableSet.empty
  adj_iff x y := by simp [G, h, PartialEquiv.restr_source]

theorem regular (x : X) : deg G x = 0 := by
  simp [deg, G]

theorem expansion : Expands μ G 1 := by
  intro A hA
  by_cases hx : () ∈ A
  · have eq : A = univ := eq_univ_of_forall fun x => by cases x; exact hx
    simp [eq]
  · have eq : A = ∅ := eq_empty_of_forall_notMem fun x => by cases x; exact hx
    simp [eq]

theorem outgoing (K : Set X) (_ : K.Finite) (_ : Odd K.ncard) :
    0 ≤ (edgesOut G K).ncard := Nat.zero_le _

/-- The identity is the only possible partner map on this space. -/
theorem noCover : ¬ ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  rintro ⟨m,_,_,hm⟩
  have e : ∀ᵐ x ∂μ, False := hm.mono fun x ne => ne (Subsingleton.elim _ _)
  obtain ⟨_,z⟩ := e.exists
  exact z

/-- In particular, there is no positive parameter for (3). -/
theorem noGap (η : ℝ) (pos : 0 < η) : ¬ TutteGap μ G η := by
  intro hg
  apply noCover
  refine theoremA_b given (fun x => toFinite _) one_pos expansion ?_ pos hg
  simp [regular]

end Paper10.ZeroDegree
