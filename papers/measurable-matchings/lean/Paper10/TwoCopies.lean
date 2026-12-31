import Paper10.Fiber
import Paper10.OddCycles
import Paper10.TorusGap

/-!
# Paper 10: an expanding regular graph with two measurable sides (example)

The free group acts on two copies of the torus, and every generator exchanges the copies. The graph on the free part is a four-regular forest
with two measurable sides, and its Laplacian has the gap `1 / 2`. So it satisfies (1) and (3), but (2) fails for every `c < 1`
(`example_propositionTen`). These are the hypotheses of Proposition 10.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

/-- The homomorphism that sends both generators to the exchange of the two copies. -/
def flip : FreeGroup (Fin 2) →* Equiv.Perm Bool := FreeGroup.lift fun _ => Equiv.swap true false

instance flipAction : MulAction (FreeGroup (Fin 2)) Bool := MulAction.compHom Bool flip

theorem smul_bool (g : FreeGroup (Fin 2)) (b : Bool) : g • b = flip g b := rfl

theorem letter_smul_bool {s : FreeGroup (Fin 2)} (hs : s ∈ letters (Fin 2)) (b : Bool) : s • b = !b := by
  obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 hs
  rw [smul_bool, flip]
  cases c <;> cases b <;> simp

/-- The product of Haar measure with the uniform measure on the two copies. -/
noncomputable def twoMeasure : Measure (Torus × Bool) := fiberMeasure Bool torusMeasure

instance : IsProbabilityMeasure twoMeasure := by rw [twoMeasure]; infer_instance

theorem integral_uniform_bool (g : Bool → ℝ) : ∫ b, g b ∂uniform Bool = (g true + g false) / 2 := by
  rw [uniform, integral_smul_measure, integral_count, Fintype.sum_bool, smul_eq_mul, ENNReal.toReal_inv, Fintype.card_bool]
  norm_num; ring

theorem integral_two {g : Torus × Bool → ℝ} (hg : Integrable g twoMeasure) :
    ∫ y, g y ∂twoMeasure = ∫ p, (g (p, true) + g (p, false)) / 2 ∂torusMeasure := by
  rw [twoMeasure, fiberMeasure, integral_prod _ hg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => integral_uniform_bool fun b => g (p, b))

/-- The restrictions of a square integrable function to the copies are square integrable. -/
theorem memLp_section {f : Torus × Bool → ℝ} (hf : MemLp f 2 twoMeasure) (b : Bool) : MemLp (fun p => f (p, b)) 2 torusMeasure := by
  have he : MeasurableEmbedding fun p : Torus => (p, b) := MeasurableEmbedding.of_measurable_inverse (g := Prod.fst) (by fun_prop) (by
    have h1 : range (fun p : Torus => (p, b)) = univ ×ˢ {b} := by ext ⟨p, c⟩; simp [eq_comm]
    rw [h1]; exact MeasurableSet.univ.prod (measurableSet_singleton b)) measurable_fst fun _ => rfl
  have h1 : torusMeasure.map (fun p : Torus => (p, b)) ≤ (2 : ℝ≥0∞) • twoMeasure := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [he.map_apply, _root_.smul_apply, smul_eq_mul]
    have h2 : fiberMeasure Bool torusMeasure (((fun p : Torus => (p, b)) ⁻¹' B) ×ˢ {b}) ≤ twoMeasure B := measure_mono (by
      rintro ⟨p, c⟩ ⟨h3, h4⟩
      have h5 : c = b := h4
      rw [h5]; exact h3)
    rw [fiberMeasure_level, Fintype.card_bool] at h2
    calc torusMeasure ((fun p : Torus => (p, b)) ⁻¹' B) = 2 * (((2 : ℕ) : ℝ≥0∞)⁻¹ * torusMeasure ((fun p : Torus => (p, b)) ⁻¹' B)) := by
          rw [← mul_assoc, Nat.cast_ofNat, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul]
      _ ≤ 2 * twoMeasure B := by gcongr
  exact he.memLp_map_measure_iff.1 ((hf.smul_measure (by norm_num)).mono_measure h1)

theorem measurable_smul_two (g : FreeGroup (Fin 2)) : Measurable fun y : Torus × Bool => g • y :=
  ((continuous_smul_torus g).measurable.comp measurable_fst).prodMk ((Measurable.of_discrete (f := fun b : Bool => g • b)).comp measurable_snd)

theorem measurePreserving_two (g : FreeGroup (Fin 2)) : MeasurePreserving (fun y : Torus × Bool => g • y) twoMeasure twoMeasure := by
  have h1 : MeasurePreserving (fun b : Bool => g • b) (uniform Bool) (uniform Bool) := by
    refine ⟨Measurable.of_discrete, Measure.ext fun B _ => ?_⟩
    rw [Measure.map_apply Measurable.of_discrete (Set.toFinite B).measurableSet, uniform, _root_.smul_apply, _root_.smul_apply,
      Measure.count_apply (Set.toFinite _).measurableSet, Measure.count_apply (Set.toFinite _).measurableSet]
    rw [show (fun b : Bool => g • b) ⁻¹' B = (fun b : Bool => g⁻¹ • b) '' B by
      ext b; exact ⟨fun h => ⟨g • b, h, inv_smul_smul g b⟩, by rintro ⟨c, hc, rfl⟩; rw [mem_preimage, smul_inv_smul]; exact hc⟩,
      (MulAction.injective g⁻¹).encard_image]
  exact (measurePreserving_torusMeasure g).prod h1

theorem twoMeasure_free : twoMeasure (freePoints (FreeGroup (Fin 2)) (Torus × Bool))ᶜ = 0 := by
  have h1 : (freePoints (FreeGroup (Fin 2)) (Torus × Bool))ᶜ ⊆ (freePoints (FreeGroup (Fin 2)) Torus)ᶜ ×ˢ univ := by
    rintro ⟨p, b⟩ hp
    refine ⟨fun h => hp fun g hg h2 => h g hg (congrArg Prod.fst h2), mem_univ _⟩
  refine measure_mono_null h1 ?_
  rw [twoMeasure, fiberMeasure, Measure.prod_prod, torusMeasure_free, zero_mul]

/-- **The estimate for the two copies.** Divide a function into its even and its odd part. -/
theorem two_estimate (f : Torus × Bool → ℝ) (hf : MemLp f 2 twoMeasure) (hf0 : ∫ y, f y ∂twoMeasure = 0) :
    ∑ s ∈ letters (Fin 2), ∫ y, f (s • y) * f y ∂twoMeasure ≤ 7 / 2 * ∫ y, f y ^ 2 ∂twoMeasure := by
  have ht := memLp_section hf true
  have hn := memLp_section hf false
  let u : Torus → ℝ := fun p => (f (p, true) + f (p, false)) / 2
  let v : Torus → ℝ := fun p => (f (p, true) - f (p, false)) / 2
  have hu : MemLp u 2 torusMeasure := by
    have h1 := (ht.add hn).const_mul (1 / 2 : ℝ)
    refine h1.ae_eq (Filter.Eventually.of_forall fun p => ?_)
    change 1 / 2 * (f (p, true) + f (p, false)) = (f (p, true) + f (p, false)) / 2; ring
  have hv : MemLp v 2 torusMeasure := by
    have h1 := (ht.sub hn).const_mul (1 / 2 : ℝ)
    refine h1.ae_eq (Filter.Eventually.of_forall fun p => ?_)
    change 1 / 2 * (f (p, true) - f (p, false)) = (f (p, true) - f (p, false)) / 2; ring
  have hint : ∀ {w w' : Torus → ℝ}, MemLp w 2 torusMeasure → MemLp w' 2 torusMeasure → ∀ s : FreeGroup (Fin 2),
      Integrable (fun p => w (s • p) * w' p) torusMeasure := fun hw hw' s =>
    (hw.comp_measurePreserving (measurePreserving_torusMeasure s)).integrable_mul hw'
  have hu0 : ∫ p, u p ∂torusMeasure = 0 := by rw [← hf0, integral_two (hf.integrable one_le_two)]
  -- the odd part without its mean
  set β := ∫ p, v p ∂torusMeasure with hβ
  let v₀ : Torus → ℝ := fun p => v p - β
  have hv₀ : MemLp v₀ 2 torusMeasure := hv.sub (memLp_const β)
  have hv₀0 : ∫ p, v₀ p ∂torusMeasure = 0 := by
    change ∫ p, (v p - β) ∂torusMeasure = 0
    rw [integral_sub (hv.integrable one_le_two) (integrable_const _), integral_const, probReal_univ, one_smul, ← hβ, sub_self]
  have h1 : ∀ s ∈ letters (Fin 2), ∫ y, f (s • y) * f y ∂twoMeasure =
      ∫ p, u (s • p) * u p ∂torusMeasure - ∫ p, v₀ (s • p) * v₀ p ∂torusMeasure - β ^ 2 := by
    intro s hs
    have h2 : Integrable (fun y => f (s • y) * f y) twoMeasure := (hf.comp_measurePreserving (measurePreserving_two s)).integrable_mul hf
    have h3 : ∫ p, v₀ (s • p) ∂torusMeasure = 0 := by
      have h4 := (measurePreserving_torusMeasure s).integral_comp' (f := ⟨MulAction.toPerm s, (continuous_smul_torus s).measurable,
        (continuous_smul_torus s⁻¹).measurable⟩) v₀
      exact h4.trans hv₀0
    have h5 : Integrable (fun p => v₀ (s • p)) torusMeasure :=
      (hv₀.comp_measurePreserving (measurePreserving_torusMeasure s)).integrable one_le_two
    have h6 : ∀ p, (f (s • (p, true)) * f (p, true) + f (s • (p, false)) * f (p, false)) / 2 =
        (u (s • p) * u p - v₀ (s • p) * v₀ p) - (β * v₀ (s • p) + β * v₀ p + β ^ 2) := fun p => by
      have h7 : s • (p, true) = (s • p, false) := Prod.ext rfl (letter_smul_bool hs true)
      have h8 : s • (p, false) = (s • p, true) := Prod.ext rfl (letter_smul_bool hs false)
      rw [h7, h8]; simp only [u, v₀, v]; ring
    have i1 : Integrable (fun p => u (s • p) * u p - v₀ (s • p) * v₀ p) torusMeasure := (hint hu hu s).sub (hint hv₀ hv₀ s)
    have i2 : Integrable (fun p => β * v₀ (s • p) + β * v₀ p) torusMeasure := (h5.const_mul β).add ((hv₀.integrable one_le_two).const_mul β)
    have i3 : Integrable (fun p => β * v₀ (s • p) + β * v₀ p + β ^ 2) torusMeasure := i2.add (integrable_const _)
    rw [integral_two h2, integral_congr_ae (Filter.Eventually.of_forall h6), integral_sub i1 i3, integral_sub (hint hu hu s) (hint hv₀ hv₀ s),
      integral_add i2 (integrable_const _), integral_add (h5.const_mul β) ((hv₀.integrable one_le_two).const_mul β), integral_const_mul,
      integral_const_mul, h3, hv₀0, integral_const, probReal_univ, one_smul, mul_zero, zero_add, zero_add]
  have h2 : ∫ y, f y ^ 2 ∂twoMeasure = ∫ p, u p ^ 2 ∂torusMeasure + (∫ p, v₀ p ^ 2 ∂torusMeasure + β ^ 2) := by
    have h3 : ∀ p, (f (p, true) ^ 2 + f (p, false) ^ 2) / 2 = u p ^ 2 + (v₀ p ^ 2 + (2 * β * v₀ p + β ^ 2)) := fun p => by
      simp only [u, v₀, v]; ring
    have i1 : Integrable (fun p => 2 * β * v₀ p + β ^ 2) torusMeasure := ((hv₀.integrable one_le_two).const_mul _).add (integrable_const _)
    have i2 : Integrable (fun p => v₀ p ^ 2 + (2 * β * v₀ p + β ^ 2)) torusMeasure := hv₀.integrable_sq.add i1
    rw [integral_two hf.integrable_sq, integral_congr_ae (Filter.Eventually.of_forall h3), integral_add hu.integrable_sq i2,
      integral_add hv₀.integrable_sq i1, integral_add ((hv₀.integrable one_le_two).const_mul _) (integrable_const _), integral_const_mul, hv₀0,
      integral_const, probReal_univ, one_smul, mul_zero, zero_add]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2]
  have h3 := (abs_le.1 (torusMeasure_estimate u hu hu0)).2
  have h4 := (abs_le.1 (torusMeasure_estimate v₀ hv₀ hv₀0)).1
  have h5 : 0 ≤ ∑ _s ∈ letters (Fin 2), β ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg β]

end Paper10
