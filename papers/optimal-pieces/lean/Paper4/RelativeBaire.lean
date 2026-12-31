import Paper4.LowerBounds

/-!
# Paper 4: the property of Baire in the ball and in the whole space (Section 1.1)

For subsets of a ball the relative and the ambient definitions agree.
-/

namespace Paper4

open Set Filter Topology Metric

/-- Let `U ⊆ B ⊆ closure U` with an open set `U`. The trace of a meager set on `B` is meager in `B`. -/
theorem isMeagre_preimage_val {X : Type*} [TopologicalSpace X] {U B D : Set X} (hU : IsOpen U) (hUB : U ⊆ B)
    (hB : B ⊆ closure U) (hD : IsMeagre D) : IsMeagre ((↑) ⁻¹' D : Set B) := by
  rw [isMeagre_iff_countable_union_isNowhereDense] at hD ⊢
  obtain ⟨S, hS, hSc, hDS⟩ := hD
  refine ⟨(fun N => ((↑) ⁻¹' N : Set B)) '' S, ?_, hSc.image _, fun x hx => ?_⟩
  · rintro _ ⟨N, hN, rfl⟩
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨O, hO, hOx⟩ := isOpen_induced_iff.1
      (isOpen_interior : IsOpen (interior (closure ((↑) ⁻¹' N : Set B))))
    have hxO : (x : X) ∈ O := by
      have h1 : x ∈ ((↑) ⁻¹' O : Set B) := by
        rw [hOx]
        exact hx
      exact h1
    obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.1 (hB x.2) O hO hxO
    have h2 : O ∩ U ⊆ closure N := by
      rintro z ⟨hz, hzU⟩
      have h3 : (⟨z, hUB hzU⟩ : B) ∈ interior (closure ((↑) ⁻¹' N : Set B)) := by
        rw [← hOx]
        exact hz
      exact continuous_subtype_val.closure_preimage_subset N (interior_subset h3)
    have h3 : y ∈ interior (closure N) := interior_maximal h2 (hO.inter hU) ⟨hyO, hyU⟩
    rw [hS N hN] at h3
    exact h3
  · obtain ⟨N, hN, hxN⟩ := hDS hx
    exact ⟨_, ⟨N, hN, rfl⟩, hxN⟩

/-- **The relative and the ambient property of Baire agree** for the subsets of a ball (Section 1.1). -/
theorem baireMeasurable_iff_relative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {c : E} {r : ℝ} (hr : 0 < r) {A B : Set E} (hB : ball c r ⊆ B)
    (hB' : B ⊆ closedBall c r) (hA : A ⊆ B) : BaireMeasurableSet A ↔ BaireMeasurableSet ((↑) ⁻¹' A : Set B) := by
  rw [BaireMeasurableSet.iff_residualEq_isOpen, BaireMeasurableSet.iff_residualEq_isOpen]
  constructor
  · rintro ⟨O, hO, hAO⟩
    refine ⟨(↑) ⁻¹' O, hO.preimage continuous_subtype_val, ?_⟩
    have h1 : IsMeagre {x | ¬(x ∈ A ↔ x ∈ O)} := by
      change {x | ¬(x ∈ A ↔ x ∈ O)}ᶜ ∈ residual E
      filter_upwards [hAO] with x hx
      exact not_not.2 hx
    have h2 := isMeagre_preimage_val isOpen_ball hB (by rwa [closure_ball c hr.ne']) h1
    have h3 : ((↑) ⁻¹' {x | ¬(x ∈ A ↔ x ∈ O)} : Set B)ᶜ ∈ residual B := h2
    filter_upwards [h3] with x hx
    exact not_not.1 hx
  · rintro ⟨V, hV, hAV⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    refine ⟨O ∩ ball c r, hO.inter isOpen_ball, ?_⟩
    have h1 : IsMeagre {x : B | ¬((x : E) ∈ A ↔ (x : E) ∈ O)} := by
      change {x : B | ¬((x : E) ∈ A ↔ (x : E) ∈ O)}ᶜ ∈ residual B
      filter_upwards [hAV] with x hx
      exact not_not.2 hx
    have h2 : (((↑) '' {x : B | ¬((x : E) ∈ A ↔ (x : E) ∈ O)} : Set E) ∪ sphere c r)ᶜ ∈ residual E :=
      h1.image_val.union (isMeagre_sphere c hr)
    filter_upwards [h2] with x hx
    rw [mem_compl_iff, mem_union, not_or] at hx
    have h3 : ∀ hxB : x ∈ B, (x ∈ A ↔ x ∈ O) := fun hxB => by
      by_contra h4
      exact hx.1 ⟨⟨x, hxB⟩, h4, rfl⟩
    refine (⟨fun h4 => ⟨(h3 (hA h4)).1 h4, ?_⟩, fun h4 => (h3 (hB h4.2)).2 h4.1⟩ : x ∈ A ↔ x ∈ O ∩ ball c r)
    rw [← closedBall_diff_sphere]
    exact ⟨hB' (hA h4), hx.2⟩

end Paper4
