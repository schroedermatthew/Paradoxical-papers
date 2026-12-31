import Paper8.OrbitCharts
import Paper8.Invariant
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! §7.2. The lifting formula for individual invariant probabilities.
Integrate the uniform fiber averages and represent the resulting
positive functional. -/

open Set MeasureTheory
open scoped CompactlySupported
namespace Paper8
variable {G Q X Y : Type} [Group G] [Group Q]
    [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MulAction G X] [MulAction Q Y] [ContinuousConstSMul G X] [ContinuousConstSMul Q Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- §7.2. Every invariant probability on the quotient lifts by the
uniform measure on each finite fiber, with the stated integral formula. -/
theorem lift_invariant_probability (π : G →* Q) {ρ : X → Y} {b : ℕ}
    (hc : Continuous ρ) (ho : IsOpenMap ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x)
    (fib : Y → Finset X) (mem : ∀ y x, x ∈ fib y ↔ ρ x = y)
    (card : ∀ y, (fib y).card = b) (μ : Measure Y)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure Q Y μ] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ SMulInvariantMeasure G X ν ∧ ν.map ρ = μ ∧
      ∀ f : C(X,ℝ), (∫ x, f x ∂ν) = ∫ y, (b : ℝ)⁻¹ * ∑ x ∈ fib y, f x ∂μ := by
  let : CompactSpace Y := hs.compactSpace hc
  let A (f : C(X,ℝ)) (y : Y) := (b : ℝ)⁻¹ * ∑ x ∈ fib y, f x
  have hA (f) : Integrable (A f) μ :=
    (continuous_const.mul (continuous_fiber_sum hc ho hs fib mem card f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Φ : C_c(X,ℝ) →ₚ[ℝ] ℝ := {
    toFun u := ∫ y, A u.toContinuousMap y ∂μ
    map_smul' := by
      intro r u
      change (∫ y, A (r • u.toContinuousMap) y ∂μ) = r * ∫ y, A u.toContinuousMap y ∂μ
      rw [← integral_const_mul]
      simp only [A,smul_apply,smul_eq_mul,← Finset.mul_sum,mul_left_comm r]
    map_add' := by
      intro u v
      change (∫ y, A (u.toContinuousMap + v.toContinuousMap) y ∂μ) = _
      rw [← integral_add (hA _) (hA _)]
      simp only [A,add_apply,Finset.sum_add_distrib,mul_add]
    monotone' := by
      intro u v h
      refine integral_mono (hA _) (hA _) fun y => ?_
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity) }
  let ν := RealRMK.rieszMeasure Φ
  have rep (f : C(X,ℝ)) : (∫ x, f x ∂ν) = ∫ y, A f y ∂μ :=
    RealRMK.integral_rieszMeasure Φ ⟨f,HasCompactSupport.of_compactSpace _⟩
  have norm (y : Y) : A 1 y = 1 := by
    obtain ⟨x,hx⟩ := hs y
    have hb : 0 < b := (Finset.card_pos.mpr ⟨x,(mem _ _).mpr hx⟩).trans_eq (card y)
    simp [A,card,hb.ne']
  have prob : IsProbabilityMeasure ν := by
    apply isProbabilityMeasure_iff_real.mpr
    simpa only [one_apply,norm,integral_const,smul_eq_mul,mul_one,probReal_univ] using rep 1
  have push : ν.map ρ = μ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro u
    let f := u.toContinuousMap
    let k : C(X,ℝ) := ⟨fun x => f (ρ x),f.continuous.comp hc⟩
    have eq (y : Y) : A k y = f y := by
      obtain ⟨x,hx⟩ := hs y
      have hb : 0 < b := (Finset.card_pos.mpr ⟨x,(mem _ _).mpr hx⟩).trans_eq (card y)
      have heq : ∑ x ∈ fib y, k x = ∑ _x ∈ fib y, f y :=
        Finset.sum_congr rfl fun z hz => congrArg f ((mem _ _).mp hz)
      unfold A
      rw [heq,Finset.sum_const,nsmul_eq_mul,card,← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hb).ne',one_mul]
    change (∫ y, f y ∂ν.map ρ) = ∫ y, f y ∂μ
    rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable]
    change (∫ x, k x ∂ν) = _
    rw [rep]
    simp_rw [eq]
  refine ⟨ν,prob,⟨?_⟩,push,rep⟩
  intro g S hS
  let T := Homeomorph.smul (α := X) g
  have reg : (ν.map T).Regular := Measure.Regular.map T
  have e : ν.map T = ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro u
    let f := u.toContinuousMap
    let k : C(X,ℝ) := ⟨fun x => f (g • x),f.continuous.comp (continuous_const_smul _)⟩
    have eqv (y : Y) : A k y = A f (π g • y) := by
      apply congrArg ((b : ℝ)⁻¹ * ·)
      apply Finset.sum_nbij (fun x => g • x)
      · intro x hx
        rw [mem,he,(mem _ _).mp hx]
      · exact (MulAction.injective _).injOn
      · intro z hz
        exact ⟨g⁻¹ • z, (mem _ _).mpr (by rw [he,map_inv,(mem _ _).mp hz,inv_smul_smul]),
          smul_inv_smul _ _⟩
      · intro x _
        rfl
    change (∫ x, f x ∂ν.map T) = ∫ x, f x ∂ν
    rw [integral_map T.continuous.aemeasurable f.continuous.aestronglyMeasurable]
    change (∫ x, k x ∂ν) = _
    rw [rep,rep]
    simp_rw [eqv]
    exact (measurePreserving_smul (π g) μ).integral_comp
      (Homeomorph.smul (α := Y) (π g)).measurableEmbedding (A f)
  exact (Measure.map_apply T.continuous.measurable hS).symm.trans (congrArg (· S) e)

end Paper8
