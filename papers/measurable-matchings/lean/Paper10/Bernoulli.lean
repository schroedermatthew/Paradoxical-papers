import Paper10.FreePart
import Paper10.TorusShift
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Paper 10: Bernoulli shifts (Section 9)

`Γ` acts on `[0, 1] ^ Γ` by shifts. The points that are fixed by no element other than the identity form the invariant Borel set `FreePart Γ`,
and this set has full measure (`product_free`). If `Γ` is not amenable, then the graph of a finite symmetric set of generators on the free part
has a spectral gap (`bernoulli_gap`). This is the result that the paper quotes as a theorem of Kesten [LN11, Corollary 2.2]. For the proof we
replace the interval by the circle. This changes nothing up to null sets, and the shift on `(ℝ / ℤ) ^ Γ` permutes the characters.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal unitInterval

variable {Γ : Type*} [Group Γ]

/-- The shift by `g`. -/
def translate (g : Γ) (x : Γ → I) : Γ → I := fun a => x (a * g)

theorem translate_one (x : Γ → I) : translate 1 x = x := by funext a; rw [translate, mul_one]

theorem translate_mul (g g' : Γ) (x : Γ → I) : translate (g * g') x = translate g (translate g' x) := by funext a; simp only [translate, mul_assoc]

theorem measurable_translate (g : Γ) : Measurable (translate g) :=
  Measurable.of_eval fun a => measurable_pi_apply (a * g)

/-- The action of `Γ` on `[0, 1] ^ Γ` by shifts. -/
instance shiftAction : MulAction Γ (Γ → I) where
  smul := translate
  one_smul := translate_one
  mul_smul := translate_mul

variable (Γ) in
/-- The product of the uniform measures. -/
noncomputable def product : Measure (Γ → I) := Measure.infinitePi fun _ : Γ => (volume : Measure I)

instance : IsProbabilityMeasure (product Γ) := by rw [product]; infer_instance

/-- The shift preserves the product measure. -/
theorem measurePreserving_translate (g : Γ) : MeasurePreserving (translate g) (product Γ) (product Γ) := by
  classical
  refine ⟨measurable_translate g, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h : translate g ⁻¹' Set.pi s t = Set.pi (s.image (· * g)) fun a => t (a * g⁻¹) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, translate, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mul_inv_cancel_right]
  rw [Measure.map_apply (measurable_translate g) (MeasurableSet.pi s.countable_toSet ht), h, product, Measure.infinitePi_pi,
    Finset.prod_image fun a _ b _ hab => mul_right_cancel hab]
  · simp only [mul_inv_cancel_right]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [mul_inv_cancel_right]; exact ht b hb

/-- Two different coordinates are different almost surely. -/
theorem measure_eq_coordinates {a b : Γ} (hab : a ≠ b) : product Γ {x | x a = x b} = 0 := by
  classical
  have h1 : (product Γ).map (fun x => (x a, x b)) = (volume : Measure I).prod volume := by
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    have h2 : (fun x : Γ → I => (x a, x b)) ⁻¹' s ×ˢ t = Set.pi ({a, b} : Finset Γ) fun c => if c = a then s else t := by
      ext x
      simp only [mem_preimage, mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        ite_true, hab.symm, ite_false]
    rw [Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) (hs.prod ht), h2, product, Measure.infinitePi_pi,
      Finset.prod_pair hab]
    · simp only [ite_true, hab.symm, ite_false]
    · intro c _; split_ifs <;> assumption
  have h3 : {x : Γ → I | x a = x b} = (fun x => (x a, x b)) ⁻¹' {p | p.1 = p.2} := rfl
  have h4 : MeasurableSet {p : I × I | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [h3, ← Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) h4, h1, Measure.measure_prod_null h4]
  refine Filter.Eventually.of_forall fun s => ?_
  have h5 : Prod.mk s ⁻¹' {p : I × I | p.1 = p.2} = {s} := by ext t; exact ⟨fun h => h.symm, fun h => h.symm⟩
  change volume (Prod.mk s ⁻¹' {p : I × I | p.1 = p.2}) = 0
  rw [h5]; exact measure_singleton s

variable (Γ) in
/-- The set of the points that are fixed by no element other than the identity. -/
abbrev FreePart : Type _ := freePoints Γ (Γ → I)

/-- The free part has full measure. -/
theorem product_free [Countable Γ] : product Γ (freePoints Γ (Γ → I))ᶜ = 0 := by
  have h : (freePoints Γ (Γ → I))ᶜ ⊆ ⋃ g : Γ, ⋃ _ : g ≠ 1, {x | x 1 = x g} := by
    intro x hx
    simp only [freePoints, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨g, hg, h1⟩ := hx
    refine mem_iUnion.2 ⟨g, mem_iUnion.2 ⟨hg, ?_⟩⟩
    have h2 : x (1 * g) = x 1 := congrFun h1 1
    rw [one_mul] at h2; exact h2.symm
  exact measure_mono_null h (measure_iUnion_null fun g => measure_iUnion_null fun hg => measure_eq_coordinates hg.symm)

variable (Γ) in
/-- The measure on the free part. -/
noncomputable def freeMeasure : Measure (FreePart Γ) := freeRestrict Γ (product Γ)

instance [Countable Γ] : IsProbabilityMeasure (freeMeasure Γ) := isProbabilityMeasure_free measurable_translate product_free

instance [Countable Γ] : StandardBorelSpace (FreePart Γ) := (measurableSet_freePoints measurable_translate).standardBorel

section Circle

/-- The point of the interval `(0, 1]` that represents a point of the circle. -/
noncomputable def toUnit (t : UnitAddCircle) : I :=
  ⟨(AddCircle.measurableEquivIoc 1 0 t : ℝ), (AddCircle.measurableEquivIoc 1 0 t).2.1.le, by
    simpa using (AddCircle.measurableEquivIoc 1 0 t).2.2⟩

theorem measurePreserving_toUnit : MeasurePreserving toUnit AddCircle.haarAddCircle volume := by
  have h1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  let j : Ioc (0 : ℝ) (0 + 1) → I := fun t => ⟨t, t.2.1.le, by simpa using t.2.2⟩
  have hj : Measurable j := measurable_subtypeVal.subtype_mk
  have h2 : MeasurePreserving j (Measure.comap Subtype.val volume) volume := by
    refine ⟨hj, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply hj hB, (MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply, unitInterval.volume_def,
      (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply]
    -- only the point zero is missing
    refine le_antisymm (measure_mono ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨j t, ht, rfl⟩
    · have h3 : (Subtype.val '' B : Set ℝ) ⊆ Subtype.val '' (j ⁻¹' B) ∪ {0} := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases h0 : (t : ℝ) = 0
        · exact .inr h0
        · exact .inl ⟨⟨t, lt_of_le_of_ne t.2.1 (Ne.symm h0), by simpa using t.2.2⟩, ht, rfl⟩
      refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
      rw [measure_singleton, add_zero]
  rw [h1]
  exact h2.comp (AddCircle.measurePreserving_equivIoc 1)

end Circle

/-- **The estimate for the Bernoulli shift.** -/
theorem bernoulli_estimate [Countable Γ] {S : Finset Γ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ b : Γ → ℝ≥0∞, ∑ s ∈ S, ∑' g, b g * b (s * g) ≤ ENNReal.ofReal κ * ∑' g, b g ^ 2) (f : (Γ → I) → ℝ)
    (hf : MemLp f 2 (product Γ)) (hf0 : ∫ x, f x ∂product Γ = 0) :
    ∑ s ∈ S, ∫ x, f (s • x) * f x ∂product Γ ≤ κ * ∫ x, f x ^ 2 ∂product Γ := by
  -- the map from the product of circles
  let ψ : (Γ → UnitAddCircle) → Γ → I := fun x a => toUnit (x a)
  have hψ : MeasurePreserving ψ (torMeasure Γ) (product Γ) := by
    refine ⟨Measurable.of_eval fun a => measurePreserving_toUnit.measurable.comp (measurable_pi_apply a), ?_⟩
    have h1 := Measure.infinitePi_map_pi (fun _ : Γ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (f := fun _ => toUnit) fun _ => measurePreserving_toUnit.measurable
    rw [torMeasure, product]
    simp only [measurePreserving_toUnit.map_eq] at h1
    exact h1
  have hint : ∀ {w : (Γ → I) → ℝ}, AEStronglyMeasurable w (product Γ) → ∫ x, w x ∂product Γ = ∫ y, w (ψ y) ∂torMeasure Γ := fun hw => by
    rw [← hψ.map_eq, integral_map hψ.measurable.aemeasurable (by rw [hψ.map_eq]; exact hw)]
  have h1 : MemLp (fun y => f (ψ y)) 2 (torMeasure Γ) := hf.comp_measurePreserving hψ
  have h2 := shift_estimate hκ h h1 (by rw [← hint hf.aestronglyMeasurable]; exact hf0)
  have h3 : ∀ s : Γ, ∫ x, f (s • x) * f x ∂product Γ = ∫ y, f (ψ (torShift s y)) * f (ψ y) ∂torMeasure Γ := fun s =>
    hint ((hf.comp_measurePreserving (measurePreserving_translate s)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  have h4 : ∫ x, f x ^ 2 ∂product Γ = ∫ y, f (ψ y) ^ 2 ∂torMeasure Γ := hint (hf.aestronglyMeasurable.pow 2)
  rw [Finset.sum_congr rfl fun s _ => h3 s, h4]
  exact h2

/-- **The spectral gap of the Bernoulli shift.** Let `S` be a finite symmetric set of generators of a group `Γ` that is not amenable. Then the graph
of `S` on the free part of `[0, 1] ^ Γ` has a spectral gap. -/
theorem bernoulli_gap [Countable Γ] {S : Finset Γ} (hS : IsGenerating S) (hΓ : ¬Amenable Γ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ SpectralGap (freeMeasure Γ) (actionGraph S (FreePart Γ)) c₀ := by
  obtain ⟨κ, h0, h1, h2⟩ := kesten hS hΓ
  exact ⟨S.card - κ, sub_pos.2 h1, spectralGap_free measurable_translate measurePreserving_translate product_free hS
    fun f hf hf0 => bernoulli_estimate h0.le h2 f hf hf0⟩

end Paper10
