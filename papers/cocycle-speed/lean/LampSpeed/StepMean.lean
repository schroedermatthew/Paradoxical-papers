import LampSpeed.Selection

/-! Section 3. Expectations of first-step observables on the skew product. -/

open MeasureTheory Finset
noncomputable section
namespace LampSpeed

variable {I X : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [Nonempty I]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def obs (f : I → X → ℝ) (p : X × (ℕ → I)) := f (p.2 0) p.1

omit [Nonempty I] in
lemma meas_obs {f : I → X → ℝ} (hf : ∀ i, Measurable (f i)) : Measurable (obs f) := by
  have m : Measurable fun p : X × I => f p.2 p.1 :=
    measurable_from_prod_countable_left hf
  exact m.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))

lemma obs_integral {f : I → X → ℝ} (mf : ∀ i, Measurable (f i))
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (obs f) (Walk.law μ (uniform I)) ∧
    (∫ p, obs f p ∂Walk.law μ (uniform I)) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ∫ x, f i x ∂μ := by
  let g (p : X × I) := f p.2 p.1
  have mg : Measurable g := measurable_from_prod_countable_left mf
  have ig : Integrable g (μ.prod (uniform I)) := by
    apply (integrable_prod_iff' mg.aestronglyMeasurable).mpr
    exact ⟨.of_forall hf, Integrable.of_finite⟩
  have hp : MeasurePreserving (fun p : X × (ℕ → I) => (p.1,p.2 0))
      (Walk.law μ (uniform I)) (μ.prod (uniform I)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval_infinitePi (fun _ : ℕ => uniform I) 0)
  refine ⟨hp.integrable_comp_of_integrable ig, (integral_preserved hp ig).trans ?_⟩
  rw [integral_prod_symm g ig, integral_fintype Integrable.of_finite, mul_sum]
  simp [measureReal_def, uniform_atom, g]

end LampSpeed
