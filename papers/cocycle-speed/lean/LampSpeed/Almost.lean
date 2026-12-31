import LampSpeed.Lower
import Mathlib.Dynamics.Ergodic.Action.Basic

/-! §1. Work with an almost-everywhere cocycle law for each pair of
elements. On a common invariant null set replace the output by the identity.
The mean, integrability and almost sure kernel condition are unchanged. -/

open MeasureTheory Filter LampSpeed.Strip LampSpeed.Wreath
noncomputable section
namespace LampSpeed

variable {G M N X : Type} [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [MeasurableSpace X] {μ : Measure X}

theorem rectify [Countable G] [MulAction G X]
    (hp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) (he : ErgodicSMul G X μ)
    (C : G → X → Wreath N) (hc : ∀ g, Measurable (C g))
    (hlaw : ∀ g h, ∀ᵐ x ∂μ, C (g*h) x = C g (h • x) * C h x)
    (ℓ : X → ℕ) (hℓ : Measurable ℓ)
    (hf : ∀ᵐ x ∂μ, {g | C g x = 1 ∧ ℓ (g • x) = ℓ x}.Finite) :
    ∃ t : Transport G N μ, t.label = ℓ ∧ ∀ᵐ x ∂μ, ∀ g, t.C g x = C g x := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ g h, C (g*h) x = C g (h • x) * C h x :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr (hlaw g)
  obtain ⟨B,hsub,hB,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let S := {x : X | ∀ a : G, a • x ∉ B}
  have ms : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => ((hp a).measurable hB).compl
  have hs : ∀ᵐ x ∂μ, x ∈ S := ae_all_iff.mpr fun a =>
    (hp a).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hnull)
  have inv (a : G) (x : X) : a • x ∈ S ↔ x ∈ S := by
    constructor
    · intro h b
      simpa [← mul_smul] using h (b*a⁻¹)
    · intro h b
      simpa [mul_smul] using h (b*a)
  let F (g : G) := S.piecewise (C g) (fun _ => 1)
  have hF (g h : G) (x : X) : F (g*h) x = F g (h • x) * F h x := by
    by_cases hx : x ∈ S
    · have hgood : ∀ g h, C (g*h) x = C g (h • x) * C h x := by
        by_contra hbad
        exact hx 1 (by rw [one_smul]; exact hsub hbad)
      simpa only [F, Set.piecewise, inv, hx, ite_true] using hgood g h
    · simp [F, inv, hx]
  refine ⟨⟨hp, ?_, F, fun g => Measurable.piecewise ms (hc g) measurable_const, hF, ℓ, hℓ, ?_⟩,
    rfl, ?_⟩
  · intro s h hinv
    rcases eventuallyEmptyOrUniv_iff.mp (he.aeconst_of_forall_preimage_smul_ae_eq h hinv) with e|e
    · exact Or.inr (ae_iff.mp e)
    · exact Or.inl (measure_eq_zero_iff_ae_notMem.mpr e)
  · filter_upwards [hs,hf] with x hx hk
    simpa [F, Set.piecewise, hx] using hk
  · filter_upwards [hs] with x hx
    intro g
    simp [F, hx]

/-- Theorem A directly for the original measurable cocycle, with the law
assumed almost everywhere for each pair. No freeness is required. -/
theorem theoremA_ae [MulAction (Wreath M) X] [IsProbabilityMeasure μ]
    (hp : ∀ g : Wreath M, MeasurePreserving (fun x : X => g • x) μ μ)
    (he : ErgodicSMul (Wreath M) X μ)
    (C : Wreath M → X → Wreath N) (hc : Measurable (Function.uncurry C))
    (hlaw : ∀ g h, ∀ᵐ x ∂μ, C (g*h) x = C g (h • x) * C h x)
    (ℓ : X → ℕ) (hℓ : Measurable ℓ)
    (hf : ∀ᵐ x ∂μ, {g | C g x = 1 ∧ ℓ (g • x) = ℓ x}.Finite)
    {r s : ℕ} (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤)
    (gen : Fin s → N) (hg : Submodule.span R (Set.range gen) = ⊤)
    (hk : 0 < rank M)
    (ht : Integrable (fun x => (length gen hg (C tau x) : ℝ)) μ)
    (hl : ∀ j, Integrable (fun x => (length gen hg (C (put (z j)) x) : ℝ)) μ) :
    let α := fun g => ∫ x, ((C g x).ht : ℝ) ∂μ
    (∀ g, α g = α tau * g.ht) ∧ (rank M:ℝ) ≤ rank N * |α tau| := by
  let : Countable M := countable_lamps z hz
  obtain ⟨t,_,h⟩ := rectify hp he C
    (fun _ => hc.comp (measurable_const.prodMk measurable_id)) hlaw ℓ hℓ hf
  have eq (g) : (fun x => (length gen hg (C g x) : ℝ)) =ᵐ[μ]
      (fun x => (length gen hg (t.C g x) : ℝ)) :=
    h.mono fun x hx => by simp only [hx]
  have hm : (fun g => ∫ x, ((C g x).ht : ℝ) ∂μ) = t.mean := by
    funext g
    exact integral_congr_ae (h.mono fun x hx => by simp only [Transport.height, hx])
  dsimp only
  simp_rw [show ∀ g, (∫ x, ((C g x).ht : ℝ) ∂μ) = t.mean g from congrFun hm]
  exact theoremA t z hz gen hg hk (ht.congr (eq _)) (fun i => (hl i).congr (eq _))

end LampSpeed
