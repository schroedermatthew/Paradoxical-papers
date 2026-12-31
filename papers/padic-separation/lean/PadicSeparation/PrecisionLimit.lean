import PadicSeparation.Scales
import PadicSeparation.Precision
import PadicSeparation.Exceptional

/-! §5. The exact upper limit for array precision, with infinite values allowed. -/
open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace PadicSeparation

theorem product_limit (u v : ℕ → ℝ≥0∞) {c : ℝ≥0∞} (pos : c ≠ 0) (fin : c ≠ ∞)
    (lim : Tendsto v atTop (𝓝 c)) :
    limsup (u*v) atTop = limsup u atTop * c := by
  apply le_antisymm
  · have a := ENNReal.limsup_mul_le' (f := atTop) (u := u) (v := v)
      (Or.inr (by rwa [lim.limsup_eq])) (Or.inr (by rwa [lim.limsup_eq]))
    rwa [lim.limsup_eq] at a
  have a := ENNReal.le_limsup_mul (f := atTop) (u := u) (v := v)
  rwa [lim.liminf_eq] at a

variable {p : ℕ} [hp : Fact p.Prime]

theorem change_scale (x : ℤ_[p]) (m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    ratio 1 m x * ENNReal.ofReal (scale p m / scale p n) =
      (V 1 m x).toENNReal / ENNReal.ofReal (scale p n) := by
  rw [ENNReal.ofReal_div_of_pos (scale_pos hn)]
  exact ENNReal.div_mul_div_cancel (ENNReal.ofReal_pos.mpr (scale_pos hm)).ne'
    ENNReal.ofReal_ne_top

theorem even_limsup (x : ℤ_[p]) :
    limsup (fun n => ratio 1 (2*n) x) atTop = L 1 x := by
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  refine le_antisymm (even.limsup_comp_le_limsup (u := fun n => ratio 1 n x)) ?_
  let f (n) := ratio 1 (nextEven n) x
  let w (n) := ENNReal.ofReal (scale p (nextEven n) / scale p n)
  have lim : Tendsto w atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (step_limit p)
  have h : L 1 x ≤ limsup (f*w) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have le : n ≤ nextEven n := by unfold nextEven; omega
    change ratio 1 n x ≤ ratio 1 (nextEven n) x * ENNReal.ofReal _
    rw [change_scale x _ _ (hn.trans_le le) hn]
    exact ENNReal.div_le_div_right (ENat.toENNReal_mono (V_one_mono x le)) _
  rw [product_limit f w one_ne_zero ENNReal.one_ne_top lim,mul_one] at h
  have t : Tendsto (fun n : ℕ => (n+1)/2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (2*n)).mono fun m hm => by omega
  exact h.trans (t.limsup_comp_le_limsup (u := fun n => ratio 1 (2*n) x))

def precisionRate (u : ℤ_[p]ˣ) := limsup
  (fun n => (precision u n).toENNReal / ENNReal.ofReal (scale p n)) atTop

theorem precision_limsup (u : ℤ_[p]ˣ) : precisionRate u = 2 * L 1 u.val := by
  let f (n) := ratio 1 (2*n) u.val
  let w (n) := ENNReal.ofReal (scale p (2*n) / scale p n)
  let e (n) := (1 : ℝ≥0∞) / ENNReal.ofReal (scale p n)
  have lim : Tendsto w atTop (𝓝 2) := by
    simpa using ENNReal.tendsto_ofReal (twice p)
  have small : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun n => 1 / scale p n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (scale_top p)
    have t := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    rw [ENNReal.ofReal_div_of_pos (scale_pos hn),ENNReal.ofReal_one]
  have eq : precisionRate u = limsup (f*w+e) atTop := by
    apply limsup_congr
    filter_upwards [eventually_gt_atTop 1] with n hn
    change _ = ratio 1 (2*n) u.val * ENNReal.ofReal _ + e n
    rw [precision_eq u hn.le,ENat.toENNReal_add,ENNReal.add_div,
      change_scale u.val _ _ (by omega) hn]
    simp [e]
  rw [eq,ENNReal.limsup_add_of_right_tendsto_zero small,
    product_limit _ _ (by norm_num) (by simp) lim,mul_comm]
  exact congrArg (2 * ·) (even_limsup u.val)

end PadicSeparation
