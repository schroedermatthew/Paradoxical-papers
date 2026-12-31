import LampSpeed.SharpGroup
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-! §5. The sharpness example with the groups and transport structure
used for the lower bound. The finite-set bound works for any word norm. -/

open MeasureTheory Filter LampSpeed.Strip
noncomputable section
namespace LampSpeed

private theorem zero_one_of_ergodic {G X : Type} [Group G] [MeasurableSpace X]
    [MulAction G X] {μ : Measure X} (he : ErgodicSMul G X μ) (s : Set X)
    (hs : MeasurableSet s) (hi : ∀ g : G, (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s) :
    μ s = 0 ∨ μ sᶜ = 0 := by
  rcases eventuallyEmptyOrUniv_iff.mp (he.aeconst_of_forall_preimage_smul_ae_eq hs hi) with h|h
  · exact Or.inr (ae_iff.mp h)
  · exact Or.inl (measure_eq_zero_iff_ae_notMem.mpr h)

private theorem pullback_ergodic {G H X : Type} [Group G] [Group H] [MeasurableSpace X]
    [MulAction H X] {μ : Measure X} (he : ErgodicSMul H X μ) (e : G ≃* H) :
    let := MulAction.compHom X e.toMonoidHom
    ErgodicSMul G X μ := by
  let := MulAction.compHom X e.toMonoidHom
  let : SMulInvariantMeasure G X μ :=
    ⟨fun g _ hs => he.measure_preimage_smul (e g) hs⟩
  refine ⟨?_⟩
  intro s hs hi
  refine he.aeconst_of_forall_preimage_smul_ae_eq hs ?_
  intro h
  obtain ⟨g,rfl⟩ := e.surjective h
  exact hi g

/-- Theorem B. This is the same Transport as in Theorem A. In particular
the label kernel is the singleton at every point. Every generator has
bounded length, and all word norms have a finite first moment. -/
theorem theoremB (k b : ℕ) (hk : 0 < k) (hb : 0 < b) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : MulAction (Wreath (Fin k → R)) X)
      (μ : Measure X) (t : Transport (Wreath (Fin k → R)) (Fin b → R) μ),
      StandardBorelSpace X ∧ IsProbabilityMeasure μ ∧
      ErgodicSMul (Wreath (Fin k → R)) X μ ∧
      (∀ᵐ x ∂μ, ∀ g : Wreath (Fin k → R), g • x = x → g = 1) ∧
      Measurable (Function.uncurry t.C) ∧ (∀ x, t.label x < b) ∧
      (∀ x, {g | t.C g x = 1 ∧ t.label (g • x) = t.label x} = {1}) ∧
      (∀ U : Finset (Wreath (Fin k → R)), ∀ L : Wreath (Fin b → R) → ℕ,
        ∃ B : ℕ, ∀ g ∈ U, ∀ x, L (t.C g x) ≤ B) ∧
      (∀ g, ∀ L : Wreath (Fin b → R) → ℕ, Integrable (fun x => (L (t.C g x) : ℝ)) μ) ∧
      (∀ w, t.Moment w) ∧ t.mean Wreath.tau = (k:ℝ)/b := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨X, m, act, μ, C, ℓ, hstd, hprob, hpmp, herg, hfree, hmeas, hlaw, hℓ, hlt, hker,
    hbd, hint, hmean⟩ := Phase.theoremB k b hk hb
  let e := Phase.wreathEquiv k
  let f := (Phase.wreathEquiv b).symm
  let := MulAction.compHom X e.toMonoidHom
  let F (g : Wreath (Fin k → R)) (x : X) := f (C (e g) x)
  have he : ErgodicSMul (Wreath (Fin k → R)) X μ := pullback_ergodic herg e
  have hm (g) : Measurable (F g) :=
    (measurable_of_countable f).comp (hmeas.comp (measurable_const.prodMk measurable_id))
  have hl (g h x) : F (g*h) x = F g (h • x) * F h x := by
    unfold F
    rw [map_mul, hlaw, map_mul]
    rfl
  have hK (x) : {g | F g x = 1 ∧ ℓ (g • x) = ℓ x} = {1} := by
    ext g
    change f (C (e g) x) = 1 ∧ ℓ (e g • x) = ℓ x ↔ g = 1
    rw [f.map_eq_one_iff, ← e.map_eq_one_iff]
    exact Set.ext_iff.mp (hker x) (e g)
  let t : Transport (Wreath (Fin k → R)) (Fin b → R) μ :=
    ⟨fun g => hpmp (e g), zero_one_of_ergodic he, F, hm, hl, ℓ, hℓ,
      .of_forall fun x => by rw [hK x]; exact Set.finite_singleton _⟩
  refine ⟨X, m, inferInstance, μ, t, hstd, hprob, he, ?_,
    measurable_from_prod_countable_right hm, hlt, hK, ?_, ?_, ?_, ?_⟩
  · exact hfree.mono fun _ hx g h => e.map_eq_one_iff.mp (hx (e g) h)
  · intro U L
    obtain ⟨B,hB⟩ := hbd (U.image e) (L ∘ f)
    exact ⟨B, fun g hg => hB _ (Finset.mem_image_of_mem e hg)⟩
  · exact fun g L => hint (e g) (L ∘ f)
  · exact fun w g => hint (e g) (w.len ∘ f)
  · change (∫ x, ((C (Phase.wreathEquiv k Wreath.tau) x).height : ℝ) ∂μ) = _
    rwa [Phase.wreathEquiv_tau]

end LampSpeed
