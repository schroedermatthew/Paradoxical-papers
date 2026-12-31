import PadicSeparation.Lower
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # §1. Borel maxima and the lower bound in (2), including infinity -/
noncomputable section
open Filter
open scoped ENNReal Classical
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

section
variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

theorem measurable_ν : Measurable (ν (p := p)) := by
  have test (s : ℕ) : MeasurableSet {x : ℤ_[p] | (s : ℕ∞) ≤ ν x} := by
    simp only [le_ν,← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  apply measurable_to_countable'
  intro k
  induction k using ENat.recTopCoe with
  | top =>
    simp only [Set.preimage_singleton,ENat.eq_top_iff_forall_ge,Set.ofPred_forall]
    exact MeasurableSet.iInter test
  | coe k =>
    have eq : ν (p := p) ⁻¹' {(k:ℕ∞)} =
        {x | (k:ℕ∞) ≤ ν x} \ {x | ((k+1:ℕ):ℕ∞) ≤ ν x} := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_sdiff,Set.mem_ofPred_eq,
        Nat.cast_succ,not_le,ENat.lt_add_one_iff (show (k:ℕ∞) ≠ ⊤ by simp)]
      exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
    rw [eq]
    exact (test k).diff (test (k+1))

theorem measurable_V (a : ℝ) (n : ℕ) : Measurable (V (p := p) a n) := by
  unfold V maxVal
  let I := Box n ⌊(n:ℝ)^a⌋₊
  let f (x : ℤ_[p]) (c : I) := if raw c = 0 then 0 else ν (value x (raw c))
  refine (measurable_of_countable (fun v : I → ℕ∞ => ⨆ c, v c)).comp
    (show Measurable f from Measurable.of_eval ?_)
  intro c
  unfold f
  by_cases h : raw c = 0
  · simp only [h,ite_true]; exact measurable_const
  simp only [ite_eq_right h]
  have hc : Continuous fun x : ℤ_[p] => value x (raw c) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)
  exact measurable_ν.comp hc.measurable
end

def ratio (a : ℝ) (n : ℕ) (x : ℤ_[p]) :=
  (V a n x).toENNReal / ENNReal.ofReal ((n:ℝ) * Real.logb p n)

def L (a : ℝ) (x : ℤ_[p]) := limsup (fun n => ratio a n x) atTop

theorem measurable_L [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (a : ℝ) :
    Measurable (L (p := p) a) := by
  apply Measurable.limsup (f := ratio a)
  exact fun n => (measurable_of_countable (fun k : ℕ∞ =>
    k.toENNReal / ENNReal.ofReal ((n:ℝ)*Real.logb p n))).comp (measurable_V a n)

theorem liminf_lower (x : ℤ_[p]) {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ≤ liminf (fun n => ratio a n x) atTop := by
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [lower_eventually x ha,eventually_ge_atTop 2] with n hn ge
  have pos : 0 < (n:ℝ) * Real.logb p n := mul_pos (by positivity)
    (Real.logb_pos (by exact_mod_cast hp.out.one_lt) (by exact_mod_cast (show 1 < n from ge)))
  unfold ratio
  generalize eq : V a n x = k
  induction k using ENat.recTopCoe with
  | top => rw [ENat.toENNReal_top,ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  | coe k =>
    have lb := ENNReal.ofReal_le_ofReal (hn k eq)
    rw [ENNReal.ofReal_div_of_pos pos,ENNReal.ofReal_natCast] at lb
    simpa using lb

theorem theorem1_left (x : ℤ_[p]) {a : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal a ≤ L a x :=
  (liminf_lower x ha).trans (liminf_le_limsup)

theorem L_mono (x : ℤ_[p]) : Monotone (fun a => L a x) := by
  intro a b le
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with n ge
  have bd := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n by exact_mod_cast ge) le)
  apply ENNReal.div_le_div_right
  apply ENat.toENNReal_mono
  apply maxVal_le
  intro c ne h
  apply le_maxVal ne
  intro i
  exact ⟨(neg_le_neg (Int.ofNat_le.mpr bd)).trans (h i).1,
    (h i).2.trans (Int.ofNat_le.mpr bd)⟩

end PadicSeparation
