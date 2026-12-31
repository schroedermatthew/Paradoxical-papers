import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Paper8.Invariant

/-! §8.6. A compact action with no invariant probability admits a
finite sum of real coboundaries uniformly above one half. Separate
the constant one from the closed downward cone of coboundaries.
Compare the Tarski argument for integral differences in Paper 5 §2.3. -/

open Set MeasureTheory
open scoped CompactlySupported
noncomputable section
namespace Paper8.Fiber
variable {Z H : Type} [MetricSpace Z] [CompactSpace Z] [Group H]
    [MulAction H Z] [ContinuousConstSMul H Z]

def shifted (g : H) (f : C(Z,ℝ)) : C(Z,ℝ) :=
  ⟨fun x => f (g⁻¹ • x),f.continuous.comp (continuous_const_smul _)⟩

def differences (H Z : Type) [Group H] [MetricSpace Z] [MulAction H Z]
    [ContinuousConstSMul H Z] : Set C(Z,ℝ) :=
  {d | ∃ g : H, ∃ f : C(Z,ℝ), d = f - shifted g f}

/-- A continuous functional nonpositive on the cone and normalized
at one is a probability on the original space. -/
private lemma contradiction_of_state [MeasurableSpace Z] [BorelSpace Z]
    (hn : NoInvariantProbability H Z) (A : C(Z,ℝ) →L[ℝ] ℝ) (mono : Monotone A)
    (unit : A 1 = 1) (invar : ∀ g : H, ∀ f : C(Z,ℝ), A (shifted g f) = A f) :
    False := by
  let Φ : C_c(Z,ℝ) →ₚ[ℝ] ℝ := {
    toFun u := A u.toContinuousMap
    map_smul' r u := map_smul A r u.toContinuousMap
    map_add' u v := map_add A u.toContinuousMap v.toContinuousMap
    monotone' := fun _ _ h => mono h }
  let μ := RealRMK.rieszMeasure Φ
  have rep (f : C(Z,ℝ)) : A f = ∫ z, f z ∂μ :=
    (RealRMK.integral_rieszMeasure Φ ⟨f,HasCompactSupport.of_compactSpace _⟩).symm
  have prob : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    simpa only [one_apply,integral_const,smul_eq_mul,mul_one] using
      ((rep 1).symm.trans unit)
  refine hn ⟨μ,prob,⟨?_⟩⟩
  intro g S hs
  let T := Homeomorph.smul (α := Z) g
  have reg : (μ.map T).Regular := Measure.Regular.map T
  have h : μ.map T = μ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change (∫ z, f.toContinuousMap z ∂μ.map T) = ∫ z, f.toContinuousMap z ∂μ
    rw [integral_map T.continuous.aemeasurable f.continuous.aestronglyMeasurable]
    let k := f.toContinuousMap
    have e := invar g⁻¹ k
    rw [rep,rep] at e
    change (∫ z, k (g • z) ∂μ) = ∫ z, k z ∂μ
    simpa only [shifted,ContinuousMap.coe_mk,inv_inv] using e
  exact (Measure.map_apply T.continuous.measurable hs).symm.trans (congrArg (· S) h)

theorem positive_difference [MeasurableSpace Z] [BorelSpace Z]
    (hn : NoInvariantProbability H Z) :
    ∃ w ∈ Submodule.span ℝ (differences H Z), ∀ x, 1/2 < w x := by
  let D := Submodule.span ℝ (differences H Z)
  let C := {u : C(Z,ℝ) | ∃ w ∈ D, u ≤ w}
  have convex : Convex ℝ C := by
    rintro u ⟨f,hf,le⟩ v ⟨g,hg,lt⟩ a b ha hb _
    refine ⟨a • f + b • g,D.add_mem (D.smul_mem a hf) (D.smul_mem b hg),fun x => ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (le x) ha) (mul_le_mul_of_nonneg_left (lt x) hb)
  by_contra bad
  have miss : (1 : C(Z,ℝ)) ∉ closure C := by
    intro h
    let U := {f : C(Z,ℝ) | MapsTo f univ (Ioi (1/2))}
    have ho : IsOpen U := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
    have hu : (1 : C(Z,ℝ)) ∈ U := fun _ _ => by
      change (1:ℝ)/2 < 1
      norm_num
    obtain ⟨u,hu,w,hw,le⟩ := mem_closure_iff.mp h U ho hu
    exact bad ⟨w,hw,fun x => lt_of_lt_of_le (hu (mem_univ x)) (le x)⟩
  obtain ⟨L,r,below,one⟩ := geometric_hahn_banach_closed_point convex.closure isClosed_closure miss
  have hr : 0 < r := by
    simpa using below 0 (subset_closure ⟨0,D.zero_mem,le_rfl⟩)
  have pos := hr.trans one
  have nonpos (f : C(Z,ℝ)) (h : f ∈ C) : L f ≤ 0 := by
    obtain ⟨w,hw,le⟩ := h
    by_contra! hp
    let t := r / L f
    have nt : 0 ≤ t := (div_pos hr hp).le
    have inC : t • f ∈ C := ⟨t • w,D.smul_mem t hw,
      fun x => mul_le_mul_of_nonneg_left (le x) nt⟩
    have lt := below _ (subset_closure inC)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne'] at lt
    exact lt_irrefl _ lt
  have hm : Monotone L := by
    intro f g le
    have h := nonpos (f-g) ⟨0,D.zero_mem,fun x => sub_nonpos.mpr (le x)⟩
    rwa [map_sub,sub_nonpos] at h
  refine contradiction_of_state hn ((L 1)⁻¹ • L) ?_ (inv_mul_cancel₀ pos.ne') ?_
  · exact fun _ _ h => mul_le_mul_of_nonneg_left (hm h) (inv_nonneg.mpr pos.le)
  · intro g f
    have mem : f - shifted g f ∈ D := Submodule.subset_span ⟨g,f,rfl⟩
    have h₁ := nonpos _ ⟨_,mem,le_rfl⟩
    have h₂ := nonpos _ ⟨_,D.neg_mem mem,le_rfl⟩
    rw [map_neg,neg_nonpos] at h₂
    have e := le_antisymm h₁ h₂
    rw [map_sub,sub_eq_zero] at e
    exact congrArg ((L 1)⁻¹ * ·) e.symm

end Paper8.Fiber
