import Paper6.MarkArrows

/-! # The finite incident-edge tests in (E2), §5.2 -/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Paper5.Reduction

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {S : Finset Γ} {n ℓ : ℕ} (A : Graph Γ B n ℓ)
  (D : Proper S) (b : B) (U : Finset Γ)

/-- Freeze all outgoing labels in the one-neighborhood of the shape.
This includes the sources of every arrow ending in the shape. -/
def incidence : Set B :=
  ⋂ x ∈ U, ⋂ v ∈ {v | D.d x v ≤ 1}, ⋂ i : Fin n,
    {z | A.step i (v⁻¹ • z) = A.step i (v⁻¹ • b)}

theorem incidence_clopen [ContinuousConstSMul Γ B] : IsClopen (A.incidence D b U) := by
  refine isClopen_biInter_finset fun x _ =>
    (D.finite x 1).isClopen_biInter fun v _ => isClopen_iInter_of_finite fun i => ?_
  exact ((A.lc i).comp_continuous (continuous_const_smul v⁻¹)).isClopen_fiber _

theorem incidence_self : b ∈ A.incidence D b U :=
  Set.mem_iInter₂.mpr fun _ _ => Set.mem_iInter₂.mpr fun _ _ => Set.mem_iInter.mpr fun _ => rfl

theorem incident_arrow {z : B} (hz : z ∈ A.incidence D b U)
    {v x : Γ} (hx : x ∈ U) (near : D.d x v ≤ 1) (i : Fin n) :
    A.endAt z v i = A.endAt b v i := by
  have he : A.step i (v⁻¹ • z) = A.step i (v⁻¹ • b) :=
    Set.mem_iInter.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hz x hx) v near) i
  rw [endAt,endAt,he]

/-- No newly arriving arrow can have its source outside the tested
neighborhood. All parallel labels, including loop slots, are fixed there. -/
theorem incident_counts (hs : ∀ s ∈ A.T, s⁻¹ ∈ S)
    (G : EdgeCounts D) {z : B} (hz : z ∈ A.incidence D b U) (v : Γ) (x : Γ) (hx : x ∈ U) :
    (G.combine (A.arrowCounts z D hs)).mult v x =
      (G.combine (A.arrowCounts b D hs)).mult v x := by
  by_cases near : D.d x v ≤ 1
  · have e : A.multiplicity z v x = A.multiplicity b v x := by
      unfold multiplicity
      simp only [A.incident_arrow D b U hz hx near]
    have f : A.multiplicity z x v = A.multiplicity b x v := by
      unfold multiplicity
      simp only [A.incident_arrow D b U hz hx (show D.d x x ≤ 1 by rw [D.self]; omega)]
    simp only [EdgeCounts.combine,arrowCounts,e,f]
  have zero (H : EdgeCounts D) : H.mult v x = 0 := by
    by_contra h
    exact near ((D.symm x v).trans_le (H.short h))
  rw [zero,zero]

end Paper6.Flow.Graph
