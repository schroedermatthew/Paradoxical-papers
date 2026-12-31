import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Positivity
import Paper8.Invariant

/-! Section 4.3. An H-invariant probability pushes forward along an
H-equivariant map. Averaging the translates of that pushforward over
left cosets gives a G-invariant probability, without normality of H. -/

open MeasureTheory
open scoped ENNReal
namespace Paper8

variable {G X Y : Type} [Group G] [MeasurableSpace X] [MulAction G X]

theorem NoInvariantProbability.component_measurable [MeasurableConstSMul G X]
    (H : Subgroup G) [H.FiniteIndex] [MeasurableSpace Y] [MulAction H Y]
    (hn : NoInvariantProbability G X) (f : Y → X) (hf : Measurable f)
    (he : ∀ (h : H) (y : Y), f (h • y) = (h : G) • f y) :
    NoInvariantProbability H Y := by
  classical
  rintro ⟨μ,hprob,hinv⟩
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  choose c hc using (QuotientGroup.mk_surjective (s := H))
  let F (i : G ⧸ H) (y : Y) := c i • f y
  have hm (i : G ⧸ H) : Measurable (F i) := (measurable_const_smul (c i)).comp hf
  let ν (i : G ⧸ H) := μ.map (F i)
  let m := (Fintype.card (G ⧸ H) : ℝ≥0∞)
  refine hn ⟨m⁻¹ • Measure.sum ν, ⟨?_⟩, ⟨?_⟩⟩
  · have h (i : G ⧸ H) : ν i Set.univ = 1 := by
      rw [show ν i = μ.map (F i) from rfl, Measure.map_apply (hm i) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by unfold m; positivity) (ENNReal.natCast_ne_top _)
  · intro g A hA
    have hg := (measurable_const_smul g) hA
    rw [smul_apply, smul_apply, Measure.sum_apply _ hg, Measure.sum_apply _ hA,
      tsum_fintype, tsum_fintype]
    apply congrArg (fun t : ℝ≥0∞ => m⁻¹ • t)
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i => ?_)
    have heq : (↑(c (g • i)) : G ⧸ H) = ↑(g * c i) := by
      change (↑(c (g • i)) : G ⧸ H) = g • (↑(c i) : G ⧸ H)
      rw [hc,hc]
    let h : H := ⟨_,QuotientGroup.eq.mp heq⟩
    have hmul : c (g • i) * (h : G) = g * c i := mul_inv_cancel_left _ _
    have pre : F i ⁻¹' ((fun x : X => g • x) ⁻¹' A) =
        (fun y : Y => h • y) ⁻¹' (F (g • i) ⁻¹' A) := by
      ext y
      simp only [Set.mem_preimage,F,he,← mul_smul,hmul]
    unfold ν
    rw [MulAction.toPerm_apply,Measure.map_apply (hm _) hg,Measure.map_apply (hm _) hA,
      pre,measure_preimage_smul]

/-- Absence of an invariant probability passes to a finite-index
component. In particular f can be the inclusion of a clopen component. -/
theorem NoInvariantProbability.component [MetricSpace X] [BorelSpace X]
    [ContinuousConstSMul G X] (H : Subgroup G) [H.FiniteIndex]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction H Y]
    [ContinuousConstSMul H Y] (hn : NoInvariantProbability G X)
    (f : Y → X) (hc : Continuous f)
    (he : ∀ (h : H) (y : Y), f (h • y) = (h : G) • f y) :
    NoInvariantProbability H Y :=
  hn.component_measurable H f hc.measurable he

end Paper8
