import Paper9.OrbitGUniform
import Paper9.EmbedQuotient

/-! Any invariant probability on the orbit quotient lifts by averaging
the continuous section over the finite kernel. No freeness is needed. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG

variable {G Q X Y : Type} [Group G] [Group Q] [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [MulAction G X] [ContinuousConstSMul G X] [MulAction Q Y] [ContinuousConstSMul Q Y]

lemma average_count {I : Type} [Fintype I] (s : I → Y → X) (c : ∀ i, Continuous (s i))
    (ν : Measure Y) {U : Set X} (h : MeasurableSet U) :
    (Measure.sum (fun i => ν.map (s i))) U =
    ∫⁻ y, ∑ i, U.indicator (1 : X → ℝ≥0∞) (s i y) ∂ν := by
  rw [Measure.sum_apply _ h,tsum_fintype,lintegral_finsetSum _
    (f := fun i y => U.indicator (1 : X → ℝ≥0∞) (s i y)) (fun i _ =>
    (measurable_one.indicator h).comp (c i).measurable)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← lintegral_indicator_one h,← lintegral_comp (measurable_one.indicator h)
    (c i).measurable]
  rfl

variable {ρ : G →* Q} (P : Embed.Projection G Q X Y ρ)
  (fiber : ∀ x y, P.π x = P.π y ↔ Orb ρ.ker x y)
  (action : ∀ g x, P.π (g • x) = ρ g • P.π x)

include fiber action in
omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul Q Y] in
lemma permute [Fintype ρ.ker] (g : G) (y : Y) (f : X → ℝ≥0∞) :
    ∑ u : ρ.ker, f (g • (u.val • P.sec y)) =
    ∑ u : ρ.ker, f (u.val • P.sec (ρ g • y)) := by
  obtain ⟨v,hv,ev⟩ := (fiber (P.sec (ρ g • y)) (g • P.sec y)).mp (by
    rw [action,P.right,P.right])
  let e : ρ.ker ≃ ρ.ker := (MulAut.conjNormal g).toEquiv.trans (Equiv.mulRight ⟨v,hv⟩)
  rw [← Equiv.sum_comp e (fun u => f (u.val • P.sec (ρ g • y)))]
  apply Finset.sum_congr rfl
  intro u _
  change f _ = f ((g * u.val * g⁻¹ * v) • P.sec (ρ g • y))
  rw [mul_smul,ev,mul_smul,inv_smul_smul,mul_smul]

include fiber action in
theorem lift_measure [Finite ρ.ker] (ν : Measure Y) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure Q Y ν] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
      ∀ U, MeasurableSet U → μ (P.π ⁻¹' U) = ν U := by
  let := Fintype.ofFinite ρ.ker
  let s (u : ρ.ker) (y : Y) := u.val • P.sec y
  have c (u) : Continuous (s u) := (continuous_const_smul _).comp P.sec_cont
  let n := (Fintype.card ρ.ker : ℝ≥0∞)
  let μ := n⁻¹ • Measure.sum (fun u => ν.map (s u))
  have pull (U) (h : MeasurableSet U) : μ (P.π ⁻¹' U) = ν U := by
    have one (u) : ν.map (s u) (P.π ⁻¹' U) = ν U := by
      rw [Measure.map_apply (c u).measurable (P.cont.measurable h)]
      congr 1
      ext y
      have e : P.π (s u y) = y := ((fiber _ _).mpr ⟨u.val,u.property,rfl⟩).symm.trans (P.right y)
      change P.π (s u y) ∈ U ↔ _
      rw [e]
    rw [smul_apply,Measure.sum_apply _ (P.cont.measurable h),tsum_fintype]
    simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]
    rw [← mul_assoc,ENNReal.inv_mul_cancel (show n ≠ 0 from Nat.cast_ne_zero.mpr
      Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),one_mul]
  refine ⟨μ,⟨by simpa using pull univ MeasurableSet.univ⟩,⟨?_⟩,pull⟩
  intro g U hu
  let f := U.indicator (1 : X → ℝ≥0∞)
  have hm : Measurable f := measurable_one.indicator hu
  rw [smul_apply,smul_apply,average_count s c ν
    (hu.preimage (continuous_const_smul g).measurable),average_count s c ν hu]
  congr 1
  rw [← (measurePreserving_smul (ρ g) ν).lintegral_comp
    (show Measurable (fun y => ∑ u, f (s u y)) from
      Finset.measurable_fun_sum _ (fun i _ => hm.comp (c i).measurable))]
  apply lintegral_congr
  intro y
  exact permute P fiber action g y f

end Paper9.OrbitG
