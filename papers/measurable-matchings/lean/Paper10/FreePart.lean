import Paper10.Cayley

/-!
# Paper 10: the free part of an action (Section 9)

A countable group `Γ` acts on a probability space `Y` by measure-preserving maps. The points that are fixed by no element other than the
identity form an invariant Borel set `freePoints Γ Y`. If almost every point is free, then the restricted measure is an invariant probability
measure on this set, and an estimate for the functions on `Y` gives a spectral gap of the graph on the free part (`spectralGap_free`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {Γ Y : Type*} [Group Γ] [MulAction Γ Y]

variable (Γ Y) in
/-- The points that are fixed by no element other than the identity. -/
def freePoints : Set Y := {y | ∀ g : Γ, g ≠ 1 → g • y ≠ y}

/-- The free part is invariant. -/
theorem smul_mem_freePoints {y : Y} (hy : y ∈ freePoints Γ Y) (g : Γ) : g • y ∈ freePoints Γ Y := by
  intro a ha h
  refine hy (g⁻¹ * a * g) (fun h1 => ha ?_) ?_
  · have h2 : a = g * (g⁻¹ * a * g) * g⁻¹ := by group
    rw [h2, h1]; group
  · rw [mul_assoc, mul_smul, mul_smul, h, inv_smul_smul]

instance : MulAction Γ (freePoints Γ Y) where
  smul g y := ⟨g • (y : Y), smul_mem_freePoints y.2 g⟩
  one_smul y := Subtype.ext (one_smul Γ (y : Y))
  mul_smul g g' y := Subtype.ext (mul_smul g g' (y : Y))

theorem coe_smul_free (g : Γ) (y : freePoints Γ Y) : ((g • y : freePoints Γ Y) : Y) = g • (y : Y) := rfl

theorem freeAction_freePoints : FreeAction Γ (freePoints Γ Y) := fun g hg y h => y.2 g hg (congrArg Subtype.val h)

variable [MeasurableSpace Y] {ν : Measure Y}

theorem measurableSet_freePoints [Countable Γ] [MeasurableEq Y] (hm : ∀ g : Γ, Measurable fun y : Y => g • y) :
    MeasurableSet (freePoints Γ Y) := by
  have h : freePoints Γ Y = ⋂ g : Γ, ⋂ _ : g ≠ 1, {y | g • y = y}ᶜ := by ext y; simp [freePoints]
  rw [h]
  exact MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hm g) measurable_id).compl

variable (Γ) in
/-- The measure on the free part. -/
noncomputable def freeRestrict (ν : Measure Y) : Measure (freePoints Γ Y) := ν.comap Subtype.val

theorem measurable_smul_free (hm : ∀ g : Γ, Measurable fun y : Y => g • y) (g : Γ) : Measurable fun y : freePoints Γ Y => g • y :=
  ((hm g).comp measurable_subtypeVal).subtype_mk

variable [Countable Γ] [MeasurableEq Y] (hm : ∀ g : Γ, Measurable fun y : Y => g • y)
include hm

/-- If almost every point is free, then the inclusion preserves the measures. -/
theorem measurePreserving_coe (h0 : ν (freePoints Γ Y)ᶜ = 0) :
    MeasurePreserving (Subtype.val : freePoints Γ Y → Y) (freeRestrict Γ ν) ν := by
  refine ⟨measurable_subtypeVal, ?_⟩
  rw [freeRestrict, (MeasurableEmbedding.subtypeVal (measurableSet_freePoints hm)).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun y hy => not_not.1 hy)

theorem isProbabilityMeasure_free [IsProbabilityMeasure ν] (h0 : ν (freePoints Γ Y)ᶜ = 0) : IsProbabilityMeasure (freeRestrict Γ ν) := ⟨by
  have h1 := (measurePreserving_coe hm h0).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h1
  rw [h1]; exact measure_univ⟩

theorem measurePreserving_smul_free (hν : ∀ g : Γ, MeasurePreserving (fun y : Y => g • y) ν ν) (h0 : ν (freePoints Γ Y)ᶜ = 0) (g : Γ) :
    MeasurePreserving (fun y : freePoints Γ Y => g • y) (freeRestrict Γ ν) (freeRestrict Γ ν) := by
  have h1 := measurePreserving_coe hm h0
  have he := MeasurableEmbedding.subtypeVal (measurableSet_freePoints hm)
  refine ⟨measurable_smul_free hm g, ?_⟩
  -- it suffices to compare the images on the whole space
  have h2 : ((freeRestrict Γ ν).map fun y : freePoints Γ Y => g • y).map Subtype.val = (freeRestrict Γ ν).map Subtype.val := by
    rw [Measure.map_map measurable_subtypeVal (measurable_smul_free hm g), h1.map_eq]
    change (freeRestrict Γ ν).map ((fun y : Y => g • y) ∘ Subtype.val) = ν
    rw [← Measure.map_map (hm g) measurable_subtypeVal, h1.map_eq, (hν g).map_eq]
  exact he.map_injective h2

theorem measure_singleton_free (h1 : ∀ y, ν {y} = 0) (y : freePoints Γ Y) : freeRestrict Γ ν {y} = 0 := by
  rw [freeRestrict, (MeasurableEmbedding.subtypeVal (measurableSet_freePoints hm)).comap_apply, image_singleton]
  exact h1 _

/-- **A spectral gap on the free part.** Let `S` be a finite symmetric set of generators. If `∑ ∫ f(s y) f(y) ≤ κ ∫ f²` for all square integrable
functions with integral zero, where the sum is over `s ∈ S`, then the graph on the free part has the spectral gap `|S| - κ`. -/
theorem spectralGap_free (hν : ∀ g : Γ, MeasurePreserving (fun y : Y => g • y) ν ν) (h0 : ν (freePoints Γ Y)ᶜ = 0) {S : Finset Γ}
    (hS : IsGenerating S) {κ : ℝ}
    (h : ∀ f : Y → ℝ, MemLp f 2 ν → ∫ y, f y ∂ν = 0 → ∑ s ∈ S, ∫ y, f (s • y) * f y ∂ν ≤ κ * ∫ y, f y ^ 2 ∂ν) :
    SpectralGap (freeRestrict Γ ν) (actionGraph S (freePoints Γ Y)) (S.card - κ) := by
  classical
  intro f hf hf0
  have h1 := measurePreserving_coe hm h0
  have he := MeasurableEmbedding.subtypeVal (measurableSet_freePoints hm)
  -- extend the function by zero
  let F : Y → ℝ := fun y => if hy : y ∈ freePoints Γ Y then f ⟨y, hy⟩ else 0
  have hF : ∀ y : freePoints Γ Y, F y = f y := fun y => dite_eq_left y.2
  have hF2 : F ∘ Subtype.val = f := funext hF
  have hFm : MemLp F 2 ν := by rw [← h1.map_eq, he.memLp_map_measure_iff, hF2]; exact hf
  have hint : ∀ g : Y → ℝ, ∫ y : freePoints Γ Y, g y ∂freeRestrict Γ ν = ∫ y, g y ∂ν := fun g => h1.integral_comp he g
  have h2 : ∫ y, F y ∂ν = 0 := by rw [← hint]; simp only [hF]; exact hf0
  have h3 := h F hFm h2
  have h4 : ∀ x : freePoints Γ Y, lap (actionGraph S (freePoints Γ Y)) f x * f x = S.card * f x ^ 2 - ∑ s ∈ S, f (s • x) * f x := fun x => by
    have hfree := freeAction_freePoints (Γ := Γ) (Y := Y)
    rw [lap, actionGraph_deg hS hfree, actionGraph_neighborSet hS hfree, tsum_image (f := f) fun _ _ _ _ h => hfree.inj h]
    rw [Finset.tsum_subtype' S fun s => f (s • x), sub_mul, Finset.sum_mul]
    ring
  have h5 : ∀ s : Γ, Integrable (fun y : freePoints Γ Y => f (s • y) * f y) (freeRestrict Γ ν) := fun s =>
    (hf.comp_measurePreserving (measurePreserving_smul_free hm hν h0 s)).integrable_mul hf
  rw [integral_congr_ae (Filter.Eventually.of_forall h4), integral_sub (hf.integrable_sq.const_mul _) (integrable_finsetSum _ fun s _ => h5 s),
    integral_const_mul, integral_finsetSum _ fun s _ => h5 s]
  have h6 : ∀ s : Γ, ∫ y : freePoints Γ Y, f (s • y) * f y ∂freeRestrict Γ ν = ∫ y, F (s • y) * F y ∂ν := fun s => by
    rw [← hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change f (s • y) * f y = F (s • (y : Y)) * F y
    rw [← coe_smul_free, hF, hF]
  have h7 : ∫ y : freePoints Γ Y, f y ^ 2 ∂freeRestrict Γ ν = ∫ y, F y ^ 2 ∂ν := by
    rw [← hint]; simp only [hF]
  rw [Finset.sum_congr rfl fun s _ => h6 s, h7]
  linarith

end Paper10
