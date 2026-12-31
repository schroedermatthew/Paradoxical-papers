import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Separation.DisjointCover
import Paper5.ChargeProbability

/-!
# The Tarski alternative in Theorem A(d)

A real function belongs to the subspace used below if all its real multiples
can be approximated by integral differences with one uniform error bound.
This absorbs the clearing of denominators in §2.3. In the absence of a
positive integral difference the subspace misses the open set of functions
below minus one. Separation gives an invariant positive linear functional.
-/

noncomputable section
namespace Paper5

open TopologicalSpace MeasureTheory
open scoped CompactlySupported Classical

namespace Separation

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]

theorem round_continuous [CompactSpace X] [ZeroDimensionalSpace X] (f : C(X, ℝ)) :
    ∃ h : C(X, ℤ), ∀ x, |(h x : ℝ) - f x| ≤ 1 := by
  let U : ℤ → Set X := fun n => {x | |(n : ℝ) - f x| < 1}
  have hopen (n : ℤ) : IsOpen (U n) := isOpen_lt (by fun_prop) continuous_const
  have hcover : ⋃ n, U n = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⌊f x⌋, ?_⟩
    change |(⌊f x⌋ : ℝ) - f x| < 1
    rw [abs_lt]
    constructor <;> linarith [Int.lt_floor_add_one (f x), Int.floor_le (f x)]
  obtain ⟨k, V, hv, hh, hd⟩ :=
    (IsOpenCover.of_sets hopen hcover).exists_finite_nonempty_disjoint_clopen_cover
  choose z hz using fun i => (hv i).2
  refine ⟨∑ i, z i • charFn (V i), fun x => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hh (Set.mem_univ x))
  rw [sum_apply, Finset.sum_eq_single i]
  · rw [smul_apply, charFn_apply, ite_eq_left (show x ∈ V i from hi), zsmul_eq_mul,
      Int.cast_id, mul_one]
    exact le_of_lt (hz i hi)
  · intro j _ hj
    have h : x ∉ V j := fun hx =>
      Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hj)) hx hi
    rw [smul_apply, charFn_apply, ite_eq_right h, smul_zero]
  · simp

variable (Γ X) in
def subspace : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∃ h ∈ differences Γ X,
    ∀ x, |(h x : ℝ) - t * f x| ≤ B}
  zero_mem' := ⟨0, le_rfl, fun _ => ⟨0, (differences Γ X).zero_mem, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a + b, add_nonneg ha hb, fun t => ?_⟩
    obtain ⟨p, hp, hp'⟩ := hf t
    obtain ⟨q, hq, hq'⟩ := hg t
    refine ⟨p + q, (differences Γ X).add_mem hp hq, fun x => ?_⟩
    rw [add_apply, add_apply, Int.cast_add, mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hp' x) (hq' x))
  smul_mem' := by
    rintro c f ⟨a, ha, hf⟩
    refine ⟨a, ha, fun t => ?_⟩
    simpa only [smul_apply, smul_eq_mul, mul_assoc] using hf (t * c)

def translate (g : Γ) (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => f (g • x), f.continuous.comp (continuous_const_smul g)⟩

theorem difference_mem [CompactSpace X] [ZeroDimensionalSpace X] (g : Γ) (f : C(X, ℝ)) :
    f - translate g f ∈ subspace Γ X := by
  refine ⟨2, by norm_num, fun t => ?_⟩
  obtain ⟨h, hh⟩ := round_continuous (t • f)
  refine ⟨h - pull g h, sub_pull_mem g h, fun x => ?_⟩
  change |((h x - h (g • x) : ℤ) : ℝ) - t * (f x - f (g • x))| ≤ 2
  rw [Int.cast_sub, mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hh x) (hh (g • x))).trans (by norm_num))


def low (X : Type*) [TopologicalSpace X] := {f : C(X, ℝ) | ∀ x, f x < -1}

theorem low_open [CompactSpace X] : IsOpen (low X) := by
  have he : low X = {f : C(X, ℝ) | Set.MapsTo f Set.univ (Set.Iio (-1 : ℝ))} := by
    ext f
    simp [low, Set.MapsTo]
  rw [he]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Iio

theorem low_convex : Convex ℝ (low X) := by
  intro f hf g hg a b ha hb hab x
  change a * f x + b * g x < -1
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h, zero_add] at hab
    rw [← h, hab, zero_mul, zero_add, one_mul]
    exact hg x
  · nlinarith [mul_lt_mul_of_pos_left (hf x) h, mul_le_mul_of_nonneg_left (hg x).le hb]

theorem disjoint_low
    (hn : ¬ ∃ h : C(X, ℤ), h ∈ differences Γ X ∧ ∀ x, 1 ≤ h x) :
    Disjoint (low X) (subspace Γ X : Set C(X, ℝ)) := by
  apply Set.disjoint_left.mpr
  rintro f hf ⟨B, hb, h⟩
  obtain ⟨p, hp, he⟩ := h (-(B + 1))
  refine hn ⟨p, hp, fun x => ?_⟩
  have hh : (1 : ℝ) ≤ p x := by
    nlinarith [(abs_le.mp (he x)).1, mul_lt_mul_of_pos_left (hf x)
      (show 0 < B + 1 by linarith)]
  exact_mod_cast hh

theorem separator [CompactSpace X]
    (hd : Disjoint (low X) (subspace Γ X : Set C(X, ℝ))) :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ, L 1 = 1 ∧ Monotone L ∧ ∀ f ∈ subspace Γ X, L f = 0 := by
  obtain ⟨A, u, hA, hv⟩ :=
    geometric_hahn_banach_open low_convex low_open (subspace Γ X).convex hd
  have hu : u ≤ 0 := (hv 0 (subspace Γ X).zero_mem).trans_eq (map_zero A)
  have hneg (f : C(X, ℝ)) (hf : f ∈ low X) : A f < 0 := (hA f hf).trans_le hu
  have h1 : 0 < A 1 := by
    have h := hneg (-(1 + 1)) (by intro x; simp)
    rw [map_neg, map_add] at h
    linarith
  have hmono : Monotone A := by
    intro f g h
    by_contra! hh
    let t := (2 * A 1) / (A f - A g)
    have ht : 0 < t := div_pos (by positivity) (by linarith)
    have ht' : t * (A f - A g) = 2 * A 1 := div_mul_cancel₀ _ (by linarith)
    have hn := hneg (t • (f - g) - (1 + 1)) (by
      intro x
      change t * (f x - g x) - (1 + 1) < -1
      have hnx : t * (f x - g x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (h x))
      linarith)
    rw [map_sub, map_smul, map_sub, map_add, smul_eq_mul, ht'] at hn
    linarith
  refine ⟨(A 1)⁻¹ • A, ?_, ?_, ?_⟩
  · exact inv_mul_cancel₀ h1.ne'
  · exact fun _ _ h => mul_le_mul_of_nonneg_left (hmono h) (inv_nonneg.mpr h1.le)
  · intro f hf
    change (A 1)⁻¹ * A f = 0
    apply mul_eq_zero_of_right
    by_contra hn
    have h := hv _ ((subspace Γ X).smul_mem ((u - 1) / A f) hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at h
    linarith


theorem represented [CompactSpace X] [T2Space X]
    (L : C(X, ℝ) →L[ℝ] ℝ) (h1 : L 1 = 1) (hm : Monotone L)
    (hi : ∀ (g : Γ) f, L (translate g f) = L f) :
    HasInvariantProbability Γ X := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun f => L f.toContinuousMap
    map_add' := fun f p => map_add L f.toContinuousMap p.toContinuousMap
    map_smul' := fun r f => map_smul L r f.toContinuousMap
    monotone' := fun _ _ h => hm h }
  let μ := RealRMK.rieszMeasure Λ
  have he (f : C(X, ℝ)) : ∫ x, f x ∂μ = L f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    have hh := he 1
    rw [h1] at hh
    simpa [integral_const] using hh
  refine ⟨μ, hμ, fun g U hU => ?_⟩
  have hr : (μ.map (g • ·)).Regular := Measure.Regular.map (Homeomorph.smul g)
  have hh : μ.map (g • ·) = μ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change (∫ x, f.toContinuousMap x ∂μ.map (g • ·)) = _
    rw [integral_map (continuous_const_smul g).aemeasurable f.continuous.aestronglyMeasurable]
    exact (he (translate g f.toContinuousMap)).trans
      ((hi g f.toContinuousMap).trans (he f.toContinuousMap).symm)
  rw [← Measure.map_apply (continuous_const_smul g).measurable hU, hh]

end Separation

open Separation

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

/-- The positive integral difference required in the first step of Theorem A(d). -/
theorem positive_of_no_probability (h : ¬HasInvariantProbability Γ X) :
    ∃ f : C(X, ℤ), f ∈ differences Γ X ∧ ∀ x, 1 ≤ f x := by
  by_contra hn
  obtain ⟨L, h1, hm, hv⟩ := separator (disjoint_low hn)
  apply h
  apply represented L h1 hm
  intro g f
  have hh := hv _ (difference_mem g f)
  rw [map_sub, sub_eq_zero] at hh
  exact hh.symm

theorem no_probability_iff_positive : ¬HasInvariantProbability Γ X ↔
    ∃ f : C(X, ℤ), f ∈ differences Γ X ∧ ∀ x, 1 ≤ f x :=
  ⟨positive_of_no_probability, fun ⟨_, hf, hp⟩ => no_probability_of_positive hf hp⟩

end Paper5

