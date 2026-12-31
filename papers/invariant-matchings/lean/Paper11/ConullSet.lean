import Paper11.Circulation
import Paper11.ThreeZones
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Paper 11: an invariant conull set (Section 13.3)

The saturation of a closed null set under all finite words in the edges is a null set and a countable union of closed sets. Its complement is an invariant conull `G_δ`, and it is dense
when the measure has full support.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 Topology

variable {I X : Type} [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {M : Sys I X} {side : X → Bool} {μ : Measure X}

omit [Fintype I] in
/-- An edge preserves the measure on the whole space, because it moves only the points of its domain. -/
theorem Preserved.map_t (h : Preserved M side μ) (i : I) : MeasurePreserving (M.t i) μ μ := by
  have hm := (h.top.cont i).measurable
  have hact := (h.top.clopen i).1.measurableSet
  refine ⟨hm, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hm hB]
  have h1 := (h.pres i).measure_preimage hB.nullMeasurableSet
  rw [Measure.restrict_apply (hm hB), Measure.restrict_apply hB] at h1
  have h2 : M.t i ⁻¹' B \ M.act i = B \ M.act i := by
    ext x
    exact and_congr_left fun hx => by change M.t i x ∈ B ↔ x ∈ B; rw [(M.inv i).off x hx]
  rw [← measure_inter_add_sdiff (M.t i ⁻¹' B) hact, h1, h2, measure_inter_add_sdiff B hact]

omit [Fintype I] in
/-- Every word preserves the measure. -/
theorem Preserved.go (h : Preserved M side μ) : ∀ w : List I, MeasurePreserving (M.go w) μ μ
  | [] => MeasurePreserving.id μ
  | i :: w => (h.go w).comp (h.map_t i)

/-- **The saturation** of a set under all finite words in the edges. -/
def saturation (M : Sys I X) (A : Set X) : Set X := ⋃ w : List I, M.go w ⁻¹' A

omit [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem subset_saturation (A : Set X) : A ⊆ saturation M A := fun _ hx => mem_iUnion.2 ⟨[], hx⟩

omit [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem saturation_t (A : Set X) (i : I) (x : X) : M.t i x ∈ saturation M A ↔ x ∈ saturation M A := by
  have h1 : ∀ x, M.t i x ∈ saturation M A → x ∈ saturation M A := fun x hx => by
    obtain ⟨w, hw⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i :: w, hw⟩
  exact ⟨h1 x, fun hx => h1 _ (by rwa [Sys.t_t])⟩

theorem continuous_go (hM : M.Top) : ∀ w : List I, Continuous (M.go w)
  | [] => continuous_id
  | i :: w => (continuous_go hM w).comp (hM.cont i)

/-- **The common set** (Section 13.3). The saturation of a closed null set is a null `F_σ`, and its complement is an invariant dense conull `G_δ`. -/
theorem common_set (h : Preserved M side μ) (hpos : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0) {A : Set X} (hA : IsClosed A) (h0 : μ A = 0) :
    IsFSigma (saturation M A) ∧ μ (saturation M A) = 0 ∧ IsGδ (saturation M A)ᶜ ∧ Dense (saturation M A)ᶜ ∧
      ∀ i x, M.t i x ∈ (saturation M A)ᶜ ↔ x ∈ (saturation M A)ᶜ := by
  have h1 : ∀ w : List I, IsClosed (M.go w ⁻¹' A) := fun w => hA.preimage (continuous_go h.top w)
  have h2 : μ (saturation M A) = 0 := measure_iUnion_null fun w => by rw [(h.go w).measure_preimage hA.measurableSet.nullMeasurableSet, h0]
  refine ⟨IsFSigma.iUnion fun w => IsFSigma.of_isClosed (h1 w), h2, ?_, ?_, fun i x => not_congr (saturation_t A i x)⟩
  · rw [saturation, compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun w => (h1 w).isOpen_compl
  · rw [← interior_eq_empty_iff_dense_compl]
    by_contra h3
    exact hpos _ isOpen_interior (ne_empty_iff_nonempty.1 h3) (measure_mono_null interior_subset h2)

end Paper11
