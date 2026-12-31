import PadicSeparation.Exceptional

/-! §4.1. The double sum over degrees and dyadic scales. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace PadicSeparation

def evenAbove (n : ℕ) := 2 * (n/2 + 1)

theorem degree_cost (D : ℕ) {u : ℝ} (h : 0 ≤ u) (hu : u < 1/2) :
    (∑ n ∈ Finset.range (D+1), (n:ℝ) * u ^ evenAbove n) ≤ 4*u := by
  have low : 0 < 1-u := by linarith
  have norm : ‖u‖ < 1 := by rw [Real.norm_of_nonneg h]; linarith
  have sum : Summable fun n : ℕ => (n:ℝ) * u^n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 norm
  calc
    _ ≤ ∑ n ∈ Finset.range (D+1), (n:ℝ)*u^n := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h (by linarith)
        (show n ≤ evenAbove n by unfold evenAbove; omega)) (Nat.cast_nonneg _)
    _ ≤ ∑' n : ℕ, (n:ℝ)*u^n := sum.sum_le_tsum _ (by intros; positivity)
    _ = u / (1-u)^2 := tsum_coe_mul_geometric_of_norm_lt_one norm
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have a : 1 ≤ 4 * (1-u)^2 := by nlinarith
      simpa only [one_mul,mul_right_comm 4 _ u] using mul_le_mul_of_nonneg_right a h

def cost (C t : ℝ) (k : ℕ) :=
  ∑ n ∈ Finset.range (2^k+1), (n:ℝ) * (C * ((2:ℝ)^k)^t)^evenAbove n

theorem summable_cost {C t : ℝ} (hc : 0 ≤ C) (ht : t < 0) :
    Summable (cost C t) := by
  have h := summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) ht)
  have eq (k : ℕ) : ((2:ℝ)^k)^t = ((2:ℝ)^t)^k := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have sm := h.mul_left C
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sm.tendsto_atTop_zero.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => ?_) ?_ ((summable_nat_add_iff N).mpr (sm.mul_left 4))
  · unfold cost
    exact Finset.sum_nonneg (by intros; positivity)
  intro n
  unfold cost
  rw [eq]
  exact degree_cost _ (by positivity) (hN _ (Nat.le_add_left _ _))

theorem cost_ne_top {C t : ℝ} (hc : 0 ≤ C) (ht : t < 0) :
    ∑' k, ENNReal.ofReal (cost C t k) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg _ (summable_cost hc ht)]
  · exact ENNReal.ofReal_ne_top
  · exact fun k => Finset.sum_nonneg (by intros; positivity)

end PadicSeparation
