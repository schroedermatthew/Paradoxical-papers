import PadicSeparation.Polynomials
import PadicSeparation.Limits
import Mathlib.Tactic.FieldSimp

/-! §5. The normalization at the next even degree and at twice the degree. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

theorem V_one_mono (x : ℤ_[p]) : Monotone fun n => V 1 n x := by
  intro n m le
  simp only [V,Real.rpow_one,Nat.floor_natCast,maxVal_eq]
  apply iSup_le
  rintro ⟨P,ne,deg,b⟩
  exact le_iSup_of_le ⟨P,ne,deg.trans le,fun i =>
    (b i).trans (Int.ofNat_le.mpr le)⟩ le_rfl

def scale (p n : ℕ) : ℝ := (n:ℝ)*Real.logb p n

theorem scale_pos {n : ℕ} (h : 1 < n) : 0 < scale p n := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have nn : 1 < (n:ℝ) := by exact_mod_cast h
  exact mul_pos (zero_lt_one.trans nn) (Real.logb_pos pp nn)

theorem scale_top (p : ℕ) [h : Fact p.Prime] : Tendsto (scale p) atTop atTop := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast h.out.one_lt
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact nat.atTop_mul_atTop₀ ((Real.tendsto_logb_atTop pp).comp nat)

def correction (p n : ℕ) := 1 + Real.logb p 2 / Real.logb p n

theorem correction_limit (p : ℕ) [h : Fact p.Prime] :
    Tendsto (correction p) atTop (𝓝 1) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast h.out.one_lt
  have t : Tendsto (fun n : ℕ => Real.logb p 2 / Real.logb p n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_logb_atTop pp).comp tendsto_natCast_atTop_atTop)
  have u := t.const_add 1
  rw [add_zero] at u
  exact u

omit [Fact p.Prime] in
theorem scale_ratio {n m : ℕ} :
    scale p m / scale p n =
    (m:ℝ)/n * (Real.logb p m / Real.logb p n) := by
  rw [scale,scale,div_mul_div_comm]

theorem twice (p : ℕ) [h : Fact p.Prime] :
    Tendsto (fun n => scale p (2*n) / scale p n) atTop (𝓝 2) := by
  have t := (correction_limit p).const_mul 2
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have pp : 1 < (p:ℝ) := by exact_mod_cast h.out.one_lt
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have l := Real.logb_pos pp nn
  rw [scale_ratio,Nat.cast_mul,Nat.cast_ofNat,
    Real.logb_mul (by norm_num) (by positivity),add_div,div_self l.ne',
    mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]
  unfold correction
  rw [add_comm]

def nextEven (n : ℕ) := 2*((n+1)/2)

theorem step_limit (p : ℕ) [h : Fact p.Prime] :
    Tendsto (fun n => scale p (nextEven n) / scale p n) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
    have a : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using a.const_add 1
  have u := t.mul (correction_limit p)
  rw [one_mul] at u
  have pp : 1 < (p:ℝ) := by exact_mod_cast h.out.one_lt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have le : n ≤ nextEven n := by unfold nextEven; omega
    have nn : 1 < (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (scale_pos hn),one_mul]
    exact mul_le_mul (Nat.cast_le.mpr le)
      (Real.logb_le_logb_of_le pp (by positivity) (Nat.cast_le.mpr le))
      (Real.logb_pos pp nn).le (by positivity)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have le : n ≤ nextEven n := by unfold nextEven; omega
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have l := Real.logb_pos pp nn
  have nn' : 1 < (nextEven n:ℝ) := nn.trans_le (Nat.cast_le.mpr le)
  rw [scale_ratio]
  apply mul_le_mul _ _ (div_nonneg (Real.logb_pos pp nn').le l.le) (by positivity)
  · have q := div_le_div_of_nonneg_right
      (show (nextEven n:ℝ) ≤ (n:ℝ)+1 by
        exact_mod_cast (show nextEven n ≤ n+1 by unfold nextEven; omega))
      (by positivity : 0 ≤ (n:ℝ))
    rwa [add_div,div_self (by positivity : (n:ℝ) ≠ 0)] at q
  have b := Real.logb_le_logb_of_le pp (by positivity : 0 < (nextEven n:ℝ))
    (show (nextEven n:ℝ) ≤ 2*(n:ℝ) by exact_mod_cast (show nextEven n ≤ 2*n by unfold nextEven; omega))
  rw [Real.logb_mul (by norm_num) (by positivity)] at b
  have c := div_le_div_of_nonneg_right b l.le
  rw [add_div,div_self l.ne',add_comm] at c
  exact c

end PadicSeparation
