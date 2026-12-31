import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Real
import Paper5.ChargeFlow

/-!
# Proposition 6 for a countable nonamenable group

The space of sign patterns carries the Euler charge. A strictly positive
sum of differences on this space excludes every invariant Borel probability.
-/

noncomputable section
namespace Paper5

open MeasureTheory TopologicalSpace
open scoped Classical

variable {Γ S X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X]

def HasInvariantProbability (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X] :=
  let _ := borel X
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧
    ∀ (g : Γ) (U : Set X), MeasurableSet U → μ ((g • ·) ⁻¹' U) = μ U

theorem HasInvariantProbability.positiveCharge (h : HasInvariantProbability Γ X) :
    ∃ μ : ClopenCharge Γ X ℝ, ∀ U, 0 ≤ μ.val U := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨m, hm, hi⟩ := h
  refine ⟨⟨fun U => m.real U, ?_, ?_, ?_⟩, fun _ => measureReal_nonneg⟩
  · simp [Measure.real]
  · intro U V hd
    exact measureReal_union (Clopens.coe_disjoint.mpr hd) V.isOpen.measurableSet
  · intro g U
    exact congrArg ENNReal.toReal (hi g U U.isOpen.measurableSet)

/-- The stronger clopen obstruction at the end of §4.2 uses only finite additivity. -/
theorem no_positive_charge_of_positive [CompactSpace X] {f : C(X, ℤ)}
    (hf : f ∈ differences Γ X) (hp : ∀ x, 1 ≤ f x) :
    ¬ ∃ μ : ClopenCharge Γ X ℝ, ∀ U, 0 ≤ μ.val U := by
  rintro ⟨μ,hμ⟩
  have hn : 0 ≤ μ.toCharge.val (f - 1) := by
    rw [ClopenCharge.formula]
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨x, rfl⟩ := ClopenCharge.mem_values.mp hi
    have hx : 0 ≤ (f - 1) x := sub_nonneg.mpr (hp x)
    rw [zsmul_eq_mul]
    exact mul_nonneg (Int.cast_nonneg hx) (hμ _)
  have he : μ.toCharge.val f = 0 := μ.toCharge.differences_le_ker hf
  rw [map_sub, he, μ.toCharge.unit] at hn
  norm_num at hn

theorem no_probability_of_positive [CompactSpace X] {f : C(X, ℤ)}
    (hf : f ∈ differences Γ X) (hp : ∀ x, 1 ≤ f x) : ¬HasInvariantProbability Γ X := by
  exact fun h => no_positive_charge_of_positive hf hp h.positiveCharge

namespace Flow
open Euler

variable [Fintype S] (δ : S → Γ) (N : ℕ)

def read (b : Γ) (s : S) (x : Channel Γ S → Bool) : ℤ :=
  ∑ k ∈ Finset.range N, if x ⟨b, s, k⟩ then 1 else 0

omit [Group Γ] [Fintype S] in
theorem read_cont (b : Γ) (s : S) : Continuous (read N b s) := by
  apply continuous_finsetSum
  exact fun k _ => (continuous_of_discreteTopology (f := fun a : Bool =>
    if a then (1 : ℤ) else 0)).comp (continuous_apply (⟨b, s, k⟩ : Channel Γ S))

theorem read_thresholds {a : Γ × S → ℝ} (ha : a ∈ flows δ N) (b : Γ) (s : S) :
    read N b s (sign (thresholds a)) = (⌊a (b, s)⌋₊ : ℤ) := by
  have h := ha.1 (b, s)
  have he : (Finset.range N).filter (fun k => sign (thresholds a) ⟨b, s, k⟩ = true) =
      Finset.range ⌊a (b, s)⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, sign, decide_eq_true_iff, thresholds,
      sub_nonneg, ← Nat.le_floor_iff h.1]
    have hle := Nat.floor_le_of_le h.2
    omega
  rw [read, ← Finset.sum_filter, he, Finset.sum_const, Finset.card_range]
  simp

def excess (x : Channel Γ S → Bool) : ℤ :=
  ∑ s, (read N (δ s) s x - read N 1 s x)


theorem positive_sample (hN : Fintype.card S < N) {a : Γ × S → ℝ} (ha : a ∈ flows δ N) :
    1 ≤ excess δ N (sign (thresholds a)) := by
  have he : divergence δ 1 a ≤ (excess δ N (sign (thresholds a)) : ℝ) + Fintype.card S := by
    rw [divergence, excess, Int.cast_sum]
    nth_rw 1 [show (Fintype.card S : ℝ) = ∑ _ : S, (1 : ℝ) by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    rw [one_mul, read_thresholds δ N ha, read_thresholds δ N ha, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
    linarith [Nat.floor_le (ha.1 (1, s)).1, Nat.lt_floor_add_one (a (δ s, s))]
  have hn : (Fintype.card S : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hh : (1 : ℝ) ≤ (excess δ N (sign (thresholds a)) : ℝ) := by
    linarith [ha.2 (1 : Γ)]
  exact_mod_cast hh

theorem positive (hN : Fintype.card S < N) (x : Codes (family δ N)) :
    1 ≤ excess δ N x.val := by
  have hc : Continuous (excess δ N) :=
    continuous_finsetSum _ fun s _ => (read_cont N (δ s) s).sub (read_cont N 1 s)
  apply closure_minimal (s := sign '' family δ N) _ (isClosed_le continuous_const hc) x.property
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact positive_sample δ N hN ha

theorem no_clopen_probability (hN : Fintype.card S < N) :
    ¬ ∃ μ : ClopenCharge Γ (Codes (family δ N)) ℝ, ∀ U, 0 ≤ μ.val U := by
  let f (s : S) : C(Codes (family δ N), ℤ) :=
    ⟨fun x => read N 1 s x.val, (read_cont N 1 s).comp continuous_subtypeVal⟩
  have h : (∑ s, (pull (δ s)⁻¹ (f s) - f s)) ∈ differences Γ (Codes (family δ N)) := by
    apply AddSubgroup.sum_mem
    intro s _
    simpa only [neg_sub] using
      (differences Γ (Codes (family δ N))).neg_mem (sub_pull_mem (δ s)⁻¹ (f s))
  apply no_positive_charge_of_positive h
  intro x
  rw [sum_apply]
  refine (positive δ N hN x).trans_eq (Finset.sum_congr rfl ?_)
  intro s _
  rw [sub_apply, pull_apply]
  change read N (δ s) s x.val - read N 1 s x.val =
    read N 1 s ((δ s)⁻¹ • x).val - read N 1 s x.val
  apply congrArg (· - read N 1 s x.val)
  apply Finset.sum_congr rfl
  intro k _
  change (if x.val ⟨δ s, s, k⟩ then (1 : ℤ) else 0) =
    if x.val ⟨((δ s)⁻¹)⁻¹ * 1, s, k⟩ then 1 else 0
  rw [inv_inv, mul_one]

theorem no_probability (hN : Fintype.card S < N) :
    ¬HasInvariantProbability Γ (Codes (family δ N)) := by
  exact fun h => no_clopen_probability δ N hN h.positiveCharge

end Flow

open Paper5.Flow Euler
universe u

/-- Proposition 6 without the additional topological amenability conclusion. -/
theorem proposition6 (Γ : Type u) [Group Γ] [Countable Γ] (hΓ : ¬Paper1.IsAmenable Γ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : Nonempty X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Nonempty (Charge Γ X ℤ) ∧ ¬HasInvariantProbability Γ X := by
  obtain ⟨U, h⟩ := exists_flows hΓ
  let N := Fintype.card (U × Fin 2) + 1
  let K := family (motions U) N
  have hn : K.Nonempty := h.image thresholds
  obtain ⟨x, hx⟩ := hn
  refine ⟨Codes K, inferInstance, ⟨sample x hx⟩, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨charge (Γ := Γ) (K := K) ⟨x, hx⟩ (compact_family (motions U) N)
      (convex_family (motions U) N)⟩, ?_⟩
  exact no_probability (motions U) N (Nat.lt_succ_self _)

end Paper5

