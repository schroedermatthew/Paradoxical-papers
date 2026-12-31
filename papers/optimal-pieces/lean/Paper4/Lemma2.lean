import Paper4.VolumeInequality
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Paper 4: Lemma 2 in the form of the text (Section 3)

Isometries of a Euclidean space preserve volumes. So Lemma 2 follows from the inequality in `Paper4/VolumeInequality.lean`, which holds
for an invariant finite measure positive on every nonempty open subset of each domain. Theorem `volume_le_of_open_marks` is the form in which it is used.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric

/-! ### Isometries of a Euclidean space -/

section Isometries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal part `ρ` of the isometry `x ↦ ρ x + v`. -/
noncomputable def orthogonalPart (s : E ≃ᵢ E) : E ≃ₗᵢ[ℝ] E :=
  (s.trans (IsometryEquiv.addRight (-s 0))).toRealLinearIsometryEquivOfMapZero (by simp)

theorem apply_eq (s : E ≃ᵢ E) (x : E) : s x = orthogonalPart s x + s 0 := by simp [orthogonalPart]

/-- A central isometry is its orthogonal part. -/
theorem apply_of_central {s : E ≃ᵢ E} (h : s 0 = 0) (x : E) : s x = orthogonalPart s x := by
  rw [apply_eq s x, h, add_zero]

theorem norm_of_central {s : E ≃ᵢ E} (h : s 0 = 0) (x : E) : ‖s x‖ = ‖x‖ := by
  rw [apply_of_central h, LinearIsometryEquiv.norm_map]

theorem symm_central {s : E ≃ᵢ E} (h : s 0 = 0) : s.symm 0 = 0 := by
  rw [← h, s.symm_apply_apply, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurePreserving_isometry (s : E ≃ᵢ E) : MeasurePreserving s (volume : Measure E) volume := by
  have h1 : (s : E → E) = (fun x => x + s 0) ∘ orthogonalPart s := funext (apply_eq s)
  rw [h1]
  exact (measurePreserving_add_right volume (s 0)).comp (orthogonalPart s).measurePreserving

theorem volume_image_isometry (s : E ≃ᵢ E) (A : Set E) : volume (s '' A) = volume A := by
  have h1 := (measurePreserving_isometry s.symm).measure_preimage_equiv (f := s.symm.toHomeomorph.toMeasurableEquiv) A
  rw [← h1]
  congr 1
  exact s.toEquiv.image_eq_preimage_symm A

/-- An isometry that maps `S` onto itself preserves the volume in `S`. -/
theorem measurePreserving_restrict {s : E ≃ᵢ E} {S : Set E} (hS : MeasurableSet S) (h : ∀ x, s x ∈ S ↔ x ∈ S) :
    MeasurePreserving s ((volume : Measure E).restrict S) (volume.restrict S) := by
  have h1 := (measurePreserving_isometry s).restrict_preimage hS
  rwa [show s ⁻¹' S = S from Set.ext h] at h1

end Isometries

/-! ### Lemma 2 -/

/-- **Lemma 2 in the form in which it is used.** Let the isometries `c l` map the open set `S` of finite volume onto itself, and let
the sets `D l ⊆ S` be open. Suppose that the open sets `M t` are pairwise disjoint, and that in every `D l` the
points `x` with `x ∈ M (l, true)` or `c l x ∈ M (l, false)` are dense. Then the volumes of the sets `D l` add up
to at most the volume of `S`. -/
theorem volume_le_of_open_marks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I] {S : Set E} (hS : IsOpen S)
    (hfin : volume S ≠ ⊤) {c : I → E ≃ᵢ E} (hc : ∀ l x, c l x ∈ S ↔ x ∈ S) {D : I → Set E}
    (hD : ∀ l, IsOpen (D l)) (hDS : ∀ l, D l ⊆ S) {M : I × Bool → Set E} (hM : ∀ t, IsOpen (M t))
    (hdis : ∀ t u, t ≠ u → Disjoint (M t) (M u))
    (hdense : ∀ l, D l ⊆ closure (M (l, true) ∪ c l ⁻¹' M (l, false))) : ∑ l, volume (D l) ≤ volume S := by
  haveI : IsFiniteMeasure ((volume : Measure E).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have h1 : ∀ {O : Set E}, IsOpen O → O ⊆ S → (volume : Measure E).restrict S O = volume O := fun hO h => by
    rw [Measure.restrict_apply hO.measurableSet, inter_eq_self_of_subset_left h]
  have h2 := volume_le_of_marks (μ := (volume : Measure E).restrict S)
    (fun l => measurePreserving_restrict hS.measurableSet (hc l)) hD
    (fun l O hO hOo hOne => by rw [h1 hOo (hO.trans (hDS l))]; exact (hOo.measure_pos _ hOne).ne') hM hdis hdense
  rw [Measure.restrict_apply_univ] at h2
  refine le_trans (le_of_eq ?_) h2
  exact Finset.sum_congr rfl fun l _ => (h1 (hD l) (hDS l)).symm

/-- **Lemma 2 (volume of choices).** Let `S` be an open set of finite volume, let the isometries `c l` map `S` onto itself, and let
the sets `D l ⊆ S` be open. The open sets `M (l, true)` and `M (l, false)` of the points of `S` that carry the mark `l⁺` or `l⁻`
are pairwise disjoint. Suppose that for every `l` the points `z ∈ D l` with `z ∈ M (l, true)` or `c l z ∈ M (l, false)` are dense in
`D l`. Then the volumes of the sets `D l` add up to at most the volume of `S`. -/
theorem lemma2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I] {S : Set E} (hS : IsOpen S) (hfin : volume S ≠ ⊤)
    {c : I → E ≃ᵢ E} (hc : ∀ l, c l '' S = S) {D : I → Set E} (hD : ∀ l, IsOpen (D l)) (hDS : ∀ l, D l ⊆ S)
    {M : I × Bool → Set E} (hM : ∀ t, IsOpen (M t)) (_hMS : ∀ t, M t ⊆ S) (hdis : ∀ t u, t ≠ u → Disjoint (M t) (M u))
    (hdense : ∀ l, D l ⊆ closure {z ∈ D l | z ∈ M (l, true) ∨ c l z ∈ M (l, false)}) :
    ∑ l, volume (D l) ≤ volume S := by
  refine volume_le_of_open_marks hS hfin (fun l x => ⟨fun h => ?_, fun h => ?_⟩) hD hDS hM hdis
    fun l => (hdense l).trans (closure_mono fun z hz => hz.2)
  · rw [← hc l] at h
    obtain ⟨y, hy, hxy⟩ := h
    rwa [← (c l).injective hxy]
  · rw [← hc l]
    exact ⟨x, h, rfl⟩

end Paper4
