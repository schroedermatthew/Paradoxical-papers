import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Section 4. From the finite counts to the speed bound. -/

noncomputable section
open Real Filter Topology
namespace LampSpeed

def capacity (b c D q m L : ℕ) : ℕ :=
  m * (2^(m+2*c) * Nat.choose (c*L + (m+2*c)) (m+2*c))^b * D^m * (1+L)^q

def width (v : ℝ) (n : ℕ) := ⌈v * n⌉₊ + 3

lemma width_pos (v : ℝ) (n : ℕ) : 0 < width v n := by unfold width; omega

lemma width_ge (v : ℝ) (n : ℕ) : v * n + 3 ≤ (width v n : ℝ) := by
  unfold width
  push_cast
  linarith [Nat.le_ceil (v * n)]

private lemma binom (l m : ℕ) (hm : 0 < m) :
    (Nat.choose (l+m) m : ℝ) ≤ (exp 1 * (1 + (l : ℝ)/m))^m := by
  have h : (Nat.factorial m : ℝ) * (Nat.choose (l+m) m : ℝ) ≤ (l+(m:ℝ))^m := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (l+m) m).symm.le.trans
      (Nat.descFactorial_le_pow _ _)
  have h' : ((m : ℝ)^m / (Nat.factorial m : ℝ)) ≤ (exp 1)^m := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ (by positivity) m
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < m.factorial := by positivity
  calc
    _ ≤ (l + (m : ℝ))^m / m.factorial := by rw [le_div_iff₀ hf, mul_comm]; exact h
    _ = ((m : ℝ)^m / m.factorial) * (1+(l : ℝ)/m)^m := by
      rw [div_mul_eq_mul_div, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hp.ne', add_comm]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h' (by positivity)

private lemma width_limit {v : ℝ} (hv : 0 < v) (c : ℕ) :
    Tendsto (fun n : ℕ => ((width v n + 2*c : ℕ) : ℝ) / n) atTop (𝓝 v) := by
  have ht : Tendsto (fun n : ℕ => ((4:ℝ) + 2*c)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => v + (4+2*(c:ℝ))/n) atTop (𝓝 v) by
      simpa using ht.const_add v) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    push_cast
    linarith [width_ge v n]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    unfold width
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ v * n by positivity)]

private lemma log_count {k n b c D q m L J A : ℕ} {r : ℝ}
    (hm : 0 < m) (hD : 1 ≤ D) (hA : 0 < A) (hJ : 0 < J) (hr : 0 < r)
    (h1 : 1 + (c*L : ℕ) / ((m+2*c : ℕ) : ℝ) ≤ r)
    (h2 : (1:ℝ) + L ≤ r * (m+2*c : ℕ))
    (h : A^(k*n) ≤ J * capacity b c D q m L) :
    let w : ℝ := (m+2*c : ℕ)
    k * log A * n ≤ log J + log w + b * (w * log (2 * (exp 1 * r))) +
      w * log D + q * (log r + log w) := by
  let w := m + 2*c
  have mw : m ≤ w := Nat.le_add_right _ _
  have hw : 0 < w := hm.trans_le mw
  have hD' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hb : (2 : ℝ)^w * (Nat.choose (c*L+w) w : ℝ) ≤ (2 * (exp 1 * r))^w := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((binom _ _ hw).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (exp_pos _).le) _))
      (by positivity)
  have hcap : (capacity b c D q m L : ℝ) ≤
      w * ((2 * (exp 1 * r))^w)^b * (D : ℝ)^w * (r * w)^q := by
    unfold capacity
    push_cast
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
    refine mul_le_mul ?_ (pow_le_pow_right₀ hD' mw) (by positivity) (by positivity)
    exact mul_le_mul (by exact_mod_cast mw) (pow_le_pow_left₀ (by positivity) hb _)
      (by positivity) (by positivity)
  have hu := Real.log_le_log (show (0:ℝ) < (A:ℝ)^(k*n) by positivity)
    ((show (A:ℝ)^(k*n) ≤ J * (capacity b c D q m L:ℝ) by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left hcap (by positivity)))
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, log_mul hr.ne' (by positivity : (w:ℝ) ≠ 0)] at hu
  rw [Nat.cast_mul] at hu
  intro
  linarith! only [hu]

private lemma log_width_limit {v : ℝ} (hv : 0 < v) (c : ℕ) :
    Tendsto (fun n => log ((width v n + 2*c : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  let w (n : ℕ) : ℝ := (width v n + 2*c : ℕ)
  have h : Tendsto w atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => v * n) (fun n => ?_)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hv)
    unfold w
    push_cast
    linarith [width_ge v n]
  have hx := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h).mul (width_limit hv c)
  rw [zero_mul] at hx
  apply hx.congr
  intro n
  change log (w n) / w n * (w n / n) = log (w n) / n
  have hpos : 0 < w n := by unfold w; have := width_pos v n; positivity
  rw [← mul_div_assoc, div_mul_cancel₀ _ hpos.ne']

theorem first_limit {k b c D q B A J : ℕ} {v : ℝ}
    (hD : 1 ≤ D) (hc : 1 ≤ c) (hJ : 0 < J) (hv : 0 < v)
    (h : ∀ᶠ n : ℕ in atTop, (2*A+1)^(k*n) ≤ J * capacity b c D q (width v n) (B*A*n)) :
    k * log (2*(A:ℝ)+1) ≤ b * (v * log (2 * (exp 1 * (1+c*B/v*A)))) + v * log D := by
  let r := 1+c*B/v*(A:ℝ)
  let Z := log (2 * (exp 1 * r))
  let w (n : ℕ) : ℝ := (width v n + 2*c : ℕ)
  have hr : 0 < r := by unfold r; positivity
  have hw : Tendsto (fun n : ℕ => w n / n) atTop (𝓝 v) := width_limit hv c
  have hl : Tendsto (fun n : ℕ => log (w n) / n) atTop (𝓝 0) := log_width_limit hv c
  have h0 (x : ℝ) : Tendsto (fun n : ℕ => x / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((((h0 (log J)).add hl).add ((hw.mul_const Z).const_mul (b:ℝ))).add
    (hw.mul_const (log D))).add (((h0 (log r)).add hl).const_mul (q:ℝ))
  simp only [zero_add, mul_zero, add_zero] at ht
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  have hw1 : (1:ℝ) ≤ w n := by unfold w; push_cast; linarith [width_ge v n, mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) n)]
  have hw2 : v * n ≤ w n := by unfold w; push_cast; linarith [width_ge v n]
  have hcx : (c:ℝ)*(B*A*n) ≤ (c*B/v)*(A:ℝ)*w n := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hv]
    convert mul_le_mul_of_nonneg_left hw2 (show (0:ℝ) ≤ c*B*(A:ℝ) by positivity) using 1; ring
  have bound : w n + (c*(B*A*n) : ℕ) ≤ r * w n := by
    unfold r
    push_cast
    linarith
  have h1 : 1 + (c*(B*A*n) : ℕ) / w n ≤ r := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < w n)]
    linarith
  have h2 : (1:ℝ) + (B*A*n : ℕ) ≤ r * w n := by
    have he : (↑(B*A*n : ℕ) : ℝ) ≤ ↑(c*(B*A*n) : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (B*A*n) hc
    linarith
  have hg := log_count (width_pos v n) hD (by positivity) hJ hr h1 h2 hn
  rw [show ((2*A+1:ℕ):ℝ) = 2*(A:ℝ)+1 by push_cast; rfl] at hg
  change k * log (2*(A:ℝ)+1) * (n:ℝ) ≤ log J + log (w n) + b * (w n * Z) +
    w n * log D + q * (log r + log (w n)) at hg
  convert (le_div_iff₀ (show 0 < (n : ℝ) by positivity)).mpr hg using 1
  ring

/-- Section 4. Divide by log A and take A to infinity after n. Fixed finite multiplicity
and all polynomial powers are allowed. -/
theorem speed_at_width {k b c D q B J : ℕ} {v : ℝ}
    (hD : 1 ≤ D) (hc : 1 ≤ c) (hJ : 0 < J) (hv : 0 < v)
    (h : ∀ A : ℕ, 0 < A → ∀ᶠ n : ℕ in atTop,
      (2*A+1)^(k*n) ≤ J * capacity b c D q (width v n) (B*A*n)) :
    (k:ℝ) ≤ b * v := by
  let C := 2 * (exp 1 * (1 + c*B/v))
  have hp : 0 < C := by unfold C; positivity
  have bound : ∀ᶠ A : ℕ in atTop, (k:ℝ) ≤ b * v + (b*v*log C + v*log D) / log A := by
    filter_upwards [eventually_gt_atTop 1] with A hA
    have ha := Nat.zero_lt_of_lt hA
    have ha' : (1 : ℝ) ≤ A := by exact_mod_cast ha
    have hh : k * log A ≤ b * (v * log (C * A)) + v * log D := by
      refine le_trans ?_ ((first_limit hD hc hJ hv (h A ha)).trans ?_)
      · gcongr; linarith
      · unfold C
        rw [mul_assoc 2, mul_assoc (exp 1), add_mul, one_mul]
        gcongr
    rw [log_mul hp.ne' (by positivity)] at hh
    rw [← sub_le_iff_le_add', le_div_iff₀ (Real.log_pos (by exact_mod_cast hA))]
    linarith
  have lim : Tendsto (fun A : ℕ => b * v + (b*v*log C + v*log D) / log A) atTop (𝓝 (b * v)) := by
    simpa using ((tendsto_const_nhds (x := b*v*log C + v*log D)).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_add (b * v)
  exact ge_of_tendsto lim bound

/-- Equation (4), sending the strip margin to zero last. -/
theorem speed_limit {k b c D q B J : ℕ} {d : ℝ}
    (hD : 1 ≤ D) (hc : 1 ≤ c) (hJ : 0 < J)
    (h : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, 0 < A → ∀ᶠ n : ℕ in atTop,
      (2*A+1)^(k*n) ≤ J * capacity b c D q (width (|d| + 4*ε) n) (B*A*n)) :
    (k:ℝ) ≤ b * |d| := by
  have ht : Tendsto (fun ε : ℝ => b * (|d| + 4*ε)) (𝓝[>] 0) (𝓝 (b * |d|)) := by
    have h0 : Continuous (fun ε : ℝ => b * (|d| + 4*ε)) := by fun_prop
    simpa using (h0.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  exact speed_at_width hD hc hJ (by positivity) (h ε hε)

end LampSpeed
