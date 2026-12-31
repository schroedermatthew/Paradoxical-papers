import LampSpeed.PhaseAction

/-! §5, Theorem B. Equality at k/b, with an essentially free ergodic action,
a finite endpoint label, and bounds on every finite set of inputs. -/

open MeasureTheory Filter Set
noncomputable section
namespace LampSpeed.Phase

variable {k b : ℕ} [NeZero b]

/-- The output at a fixed input has finite range, so every real observation of the output is integrable. -/
theorem integrable_code (g : Lamp k) (F : Lamp b → ℝ) :
    Integrable (fun x : Space k b => F (code g x.1)) (law k b) :=
  measurePreserving_fst.integrable_comp_of_integrable
    (g := fun p : Orbit k b => F (code g p)) Integrable.of_finite

theorem bounded_code (U : Finset (Lamp k)) (L : Lamp b → ℕ) :
    ∃ B : ℕ, ∀ g ∈ U, ∀ x : Space k b, L (code g x.1) ≤ B := by
  let _ := Fintype.ofFinite (Orbit k b)
  let f := fun g : Lamp k => Finset.univ.sup (fun p : Orbit k b => L (code g p))
  refine ⟨U.sup f, fun g hg x => le_trans ?_ (Finset.le_sup (f := f) hg)⟩
  exact Finset.le_sup (f := fun p : Orbit k b => L (code g p)) (Finset.mem_univ x.1)

/-- The difference of bounded phases integrates to zero. -/
theorem mean_height (g : Lamp k) :
    (∫ x : Space k b, ((code g x.1).height : ℝ) ∂law k b) = (k:ℝ) * g.height / b := by
  let f (x : Space k b) : ℝ := label x.1
  let T := fun x : Space k b => g • x
  have hT : MeasurePreserving T (law k b) (law k b) := preserves g
  have hf : Integrable f (law k b) := measurePreserving_fst.integrable_comp_of_integrable
    (g := fun p : Orbit k b => (label p : ℝ)) Integrable.of_finite
  have ht : Integrable (fun x => f (T x)) (law k b) := hT.integrable_comp_of_integrable hf
  have he : ∫ x, f (T x) ∂law k b = ∫ x, f x ∂law k b := by
    have hmeas : Measurable f := (measurable_of_countable
      (fun p : Orbit k b => (label p : ℝ))).comp measurable_fst
    rw [← integral_map hT.measurable.aemeasurable hmeas.aestronglyMeasurable, hT.map_eq]
  have h (x : Space k b) :
      ((code g x.1).height : ℝ) * b = k * (g.height : ℝ) + f (T x) - f x := by
    rw [mul_comm]
    unfold f T
    rw [first_smul]
    change (b:ℝ) * ((carry g x.1 : ℤ) : ℝ) = _
    exact_mod_cast carry_mul g x.1
  rw [eq_div_iff (show (b:ℝ) ≠ 0 by exact_mod_cast NeZero.ne b), ← integral_mul_const]
  simp_rw [h]
  have hi : Integrable (fun x => k * (g.height:ℝ) + f (T x)) (law k b) :=
    (integrable_const _).add ht
  rw [integral_sub hi hf, integral_add (integrable_const _) ht, he]
  simp

/-- Theorem B for the flattened free modules. The bound works for any
finite set of generators and any natural-valued word length. The trivial
label kernel is a pointwise statement on the entire space. -/
theorem theoremB (k b : ℕ) (hk : 0 < k) (hb : 0 < b) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : MulAction (Lamp k) X) (μ : Measure X)
      (C : Lamp k → X → Lamp b) (ℓ : X → ℕ),
      StandardBorelSpace X ∧ IsProbabilityMeasure μ ∧
      (∀ g : Lamp k, MeasurePreserving (fun x : X => g • x) μ μ) ∧
      ErgodicSMul (Lamp k) X μ ∧
      (∀ᵐ x ∂μ, ∀ g : Lamp k, g • x = x → g = 1) ∧
      Measurable (Function.uncurry C) ∧ (∀ g h x, C (g*h) x = C g (h • x) * C h x) ∧
      Measurable ℓ ∧ (∀ x, ℓ x < b) ∧
      (∀ x, {g : Lamp k | C g x = 1 ∧ ℓ (g • x) = ℓ x} = {1}) ∧
      (∀ U : Finset (Lamp k), ∀ L : Lamp b → ℕ, ∃ B : ℕ, ∀ g ∈ U, ∀ x, L (C g x) ≤ B) ∧
      (∀ g : Lamp k, ∀ L : Lamp b → ℕ, Integrable (fun x => (L (C g x) : ℝ)) μ) ∧
      (∫ x, ((C (tau k) x).height : ℝ) ∂μ) = (k:ℝ)/b := by
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  refine ⟨Space k b, inferInstance, inferInstance, law k b, fun g x => code g x.1,
    fun x => label x.1, inferInstance, inferInstance, preserves, ergodic, essentially_free, ?_,
    fun g h x => code_mul g h x.1, ?_, fun x => label_lt x.1, ?_, bounded_code,
    fun g L => integrable_code g (fun a => L a), ?_⟩
  · exact measurable_from_prod_countable_right fun g =>
      (measurable_of_finite (code g : Orbit k b → Lamp b)).comp measurable_fst
  · exact (measurable_of_finite (label : Orbit k b → ℕ)).comp measurable_fst
  · intro x
    exact Set.ext fun g => label_kernel g x.1
  · simpa only [tau, Int.cast_one, mul_one] using mean_height (b := b) (tau k)

end LampSpeed.Phase
