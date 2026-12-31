import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Paper7.ProbabilitySeparation

/-!
# Paper 7, §2.2. From absence of invariant probability to positive divergence

Normalize the separating functional and represent it by a regular Borel
probability. Riesz uniqueness under each translation then gives invariance.
Compact Hausdorff spaces suffice for this step.
-/

noncomputable section

open Set MeasureTheory
open scoped CompactlySupported

namespace Paper7.Flow

/-- An invariant probability for the given action. -/
def HasProbability (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] : Prop :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ g : G, μ.map (fun x => g • x) = μ

variable {G X : Type} [Group G] [TopologicalSpace X] [CompactSpace X]

/-- Normalize and restrict to compactly supported functions, the domain of
the Riesz–Markov–Kakutani functional. -/
def normalized (L : StrongDual ℝ C(X,ℝ)) (h1 : 0 < L 1)
    (hp : ∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) : C_c(X,ℝ) →ₚ[ℝ] ℝ where
  toFun f := L f.toContinuousMap / L 1
  map_add' f g := by
    change L (f.toContinuousMap + g.toContinuousMap) / L 1 = _
    rw [map_add, add_div]
  map_smul' c f := by
    change L (c • f.toContinuousMap) / L 1 = c • (L f.toContinuousMap / L 1)
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  monotone' f g h := by
    apply div_le_div_of_nonneg_right _ h1.le
    have hfg := hp (g.toContinuousMap - f.toContinuousMap) (fun x => sub_nonneg.mpr (h x))
    rwa [map_sub, sub_nonneg] at hfg

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- A positive functional with L(1) > 0 has a probability representing L / L(1). -/
theorem probability_of_functional (L : StrongDual ℝ C(X,ℝ)) (h1 : 0 < L 1)
    (hp : ∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ f : C(X,ℝ), (∫ x, f x ∂μ) = L f / L 1 := by
  let Λ := normalized L h1 hp
  let μ := RealRMK.rieszMeasure Λ
  have repr (f : C(X,ℝ)) : (∫ x, f x ∂μ) = L f / L 1 :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ, inferInstance, ⟨?_⟩, repr⟩
  have h : (∫ _ : X, (1:ℝ) ∂μ) = L 1 / L 1 := repr 1
  rw [integral_const, smul_eq_mul, mul_one, div_self h1.ne', measureReal_def] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

variable [MulAction G X] [ContinuousConstSMul G X]

/-- If every difference vanishes under the functional then translations
preserve its representing measure. -/
theorem invariant_of_annihilates (L : StrongDual ℝ C(X,ℝ)) (h1 : 0 < L 1)
    (hp : ∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (hv : ∀ f ∈ differences G X, L f = 0) : HasProbability G X := by
  obtain ⟨μ,hreg,hprob,repr⟩ := probability_of_functional L h1 hp
  refine ⟨μ,hprob,fun g => ?_⟩
  let e : X ≃ₜ X := Homeomorph.smul g
  change μ.map e = μ
  have : (μ.map e).Regular := Measure.Regular.map e
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h := hv _ (difference_mem g f.toContinuousMap)
  rw [map_sub, sub_eq_zero] at h
  change (∫ x, f.toContinuousMap x ∂(μ.map e)) = ∫ x, f.toContinuousMap x ∂μ
  rw [integral_map e.continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  change (∫ x, (f.toContinuousMap.comp ⟨fun y => g • y, continuous_const_smul g⟩) x ∂μ)
    = ∫ x, f.toContinuousMap x ∂μ
  rw [repr, repr, h]

/-- §2.2. Absence of an invariant probability yields continuous nonnegative
flows, supported on finitely many group elements, of positive divergence. -/
theorem positive (no : ¬ HasProbability G X) :
    ∃ (m : ℕ) (s : Fin m → G) (u : Fin m → C(X,ℝ)),
      (∀ i x, 0 ≤ u i x) ∧ ∀ x, 0 < ∑ i, (u i x - u i ((s i)⁻¹ • x)) := by
  have ex : ∃ f ∈ differences G X, ∀ x, 0 < f x := by
    by_contra miss
    obtain ⟨L,h1,hp,hv⟩ := separate (differences G X) miss
    exact no (invariant_of_annihilates L h1 hp hv)
  obtain ⟨f,hf,hs⟩ := ex
  exact nonnegative_sum hf hs

end Paper7.Flow
