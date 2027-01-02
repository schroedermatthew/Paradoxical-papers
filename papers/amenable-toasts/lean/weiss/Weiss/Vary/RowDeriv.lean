import Weiss.Vary.Penalty
import FOne.Jet

/-! # Time and active radius variations at an optimal penalty -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec rate levy rate_pos)

namespace Weiss.Vary
open scoped Topology
open Filter
open FOne (Jet)

private theorem translate_jet (t : ℝ) : Jet (fun v => t + v) t 1 0 := by
  simpa only [add_zero, zero_add] using (Jet.const t).add Jet.id

/-- The time direction is feasible to the right even when the optimum is at zero. -/
theorem Optimal.weighted_time {V : Type*} [Fintype V] {n m L b : ℕ} {P s t : ℝ}
    {N : V → Finset V} {ext : V → Vec L} {bd : V → Prop}
    {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}
    (op : Optimal n P N ext bd A b d s t u r a) (ht : t < s) :
    s^2/64 ≤ ∑ x, weight n P N ext bd A b d t u r a x * levy b (bd x) := by
  have hmin : IsLocalMinOn
      (fun v => penalty n P N ext bd A b d s (t + v) u r a) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht))] with v hv hv'
    change 0 ≤ v at hv
    change v < s - t at hv'
    rw [add_zero]
    apply op.min (t + v) u r a _ (fun _ _ => rfl) op.skew
    exact ⟨add_nonneg op.time.1 hv, by linarith only [hv']⟩
  have hline (x : V) :
      Jet (fun v => excess n P N ext bd A b d (t + v) u r a x)
        (excess n P N ext bd A b d t u r a x) (levy b (bd x)) 0 := by
    simpa only [excess, zero_add, mul_zero, zero_mul, one_mul, add_zero] using
      (Jet.const (cost n P N ext A u r a x - d x)).add
        ((translate_jet t).mul (Jet.const (levy b (bd x))))
  have hsum := Jet.sum univ (fun x _ => (hline x).cube)
  have hpen := hsum.sub ((Jet.const (s^2 / 64)).mul (translate_jet t))
  apply sub_nonneg.mp
  simpa only [weight, zero_mul, zero_add, mul_one] using hpen.rightMin hmin

/-- Only one summand varies. All other summands retain their values. -/
private theorem single_sum_jet {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ) (v : ι → ℝ)
    (i : ι) {d e : ℝ} (h : Jet (F i) (v i) d e)
    (hc : ∀ j, j ≠ i → ∀ t, F j t = v j) :
    Jet (fun t => ∑ j, F j t) (∑ j, v j) d e := by
  have hj (j : ι) : Jet (F j) (v j) (if j = i then d else 0) (if j = i then e else 0) := by
    by_cases hji : j = i
    · subst j
      simpa only [if_true] using h
    · rw [if_neg hji, if_neg hji, show F j = fun _ => v j from funext (hc j hji)]
      exact Jet.const _
  simpa using Jet.sum univ (fun j _ => hj j)

/-- Shifting the row parameter by `v` multiplies its whole exponential mass
`M` by the same factor. -/
private theorem row_exp_jet (r M k : ℝ) (hk : 0 < k) :
    Jet (fun v => r + v + M * Real.exp (-(k * v)) / k) (r + M / k) (1 - M) (M * k) := by
  have h := (translate_jet r).add
    (((Jet.const M).mul ((Jet.const k).mul Jet.id).neg.exp).div_const k)
  simp only [mul_zero, zero_mul, zero_add, add_zero, neg_zero, Real.exp_zero, one_mul,
    mul_one, neg_sq, mul_neg, neg_div, mul_div_cancel_right₀ _ hk.ne'] at h
  rw [← sub_eq_add_neg, show M * k ^ 2 / k = M * k by field_simp] at h
  exact h

/-- At positive weight, stationarity in a single row parameter normalizes
the combined exterior and interior exponential mass. -/
theorem Optimal.weighted_row {V : Type*} [Fintype V] {n m L b : ℕ} {P s t : ℝ}
    {N : V → Finset V} {ext : V → Vec L} {bd : V → Prop}
    {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}
    (op : Optimal n P N ext bd A b d s t u r a) (hP : 0 < P) (x : V)
    (hw : 0 < weight n P N ext bd A b d t u r a x) (i : Fin L) (hi : i ∈ (A x).live) :
    ext x i * Real.exp (-(rate P * r x i)) + (∑ y, kernel P N A u r a x y i) = 1 := by
  let R (v : ℝ) : V → Vec L := fun y j => if y = x ∧ j = i then r y j + v else r y j
  have hzero : R 0 = r := by
    funext y j
    simp [R]
  have hmin : IsLocalMin (fun v => penalty n P N ext bd A b d s t u (R v) a) 0 := by
    filter_upwards with v
    rw [hzero]
    exact op.min t u (R v) a op.time (fun _ _ => rfl) op.skew
  let M := ext x i * Real.exp (-(rate P * r x i)) + ∑ y, kernel P N A u r a x y i
  have hbill (v : ℝ) : bill P N ext A u (R v) a x i =
      r x i + v + M * Real.exp (-(rate P * v)) / rate P := by
    have hshift (z : ℝ) : Real.exp (rate P * (z - (r x i + v))) =
        Real.exp (rate P * (z - r x i)) * Real.exp (-(rate P * v)) := by
      rw [← Real.exp_add, sub_add_eq_sub_sub, mul_sub, sub_eq_add_neg]
    have hout : Real.exp (-(rate P * (r x i + v))) =
        Real.exp (-(rate P * r x i)) * Real.exp (-(rate P * v)) := by
      rw [← Real.exp_add, mul_add, neg_add]
    simp only [bill, M, kernel, if_pos hi, FOne.bill]
    rw [show R v x i = r x i + v by simp [R], FOne.kernel_sum, hout]
    simp_rw [hshift]
    rw [← sum_mul, ← mul_assoc, ← add_mul]
  have hj : Jet (fun v => bill P N ext A u (R v) a x i) (bill P N ext A u r a x i)
      (1 - M) (M * rate P) := by
    have hb0 : bill P N ext A u r a x i = r x i + M / rate P := by
      simp only [bill, M, kernel, if_pos hi, FOne.bill]
      rw [FOne.kernel_sum]
    rw [funext hbill, hb0]
    exact row_exp_jet _ _ _ (rate_pos hP)
  have hsum := single_sum_jet (fun j v => bill P N ext A u (R v) a x j)
    (bill P N ext A u r a x) i hj (by
      intro j hj' v
      simp [bill, FOne.bill, R, hj'])
  have hex : Jet (fun v => excess n P N ext bd A b d t u (R v) a x)
      (excess n P N ext bd A b d t u r a x) (1 - M) (M * rate P) := by
    simpa only [excess, cost, zero_add, sub_zero, add_zero] using
      (((Jet.const (heat n (A x) (u x))).add hsum).sub (Jet.const (d x))).add
        (Jet.const (t * levy b (bd x)))
  have hterms := single_sum_jet
    (fun y v => (max (excess n P N ext bd A b d t u (R v) a y) 0)^3)
    (fun y => (max (excess n P N ext bd A b d t u r a y) 0)^3) x hex.cube (by
      intro y hy v
      simp [excess, cost, bill, FOne.bill, R, hy])
  have hpen := hterms.sub (Jet.const (s^2 / 64 * t))
  have heq : weight n P N ext bd A b d t u r a x * (1 - M) = 0 := by
    simpa only [weight, sub_zero] using (hpen.localMin hmin).1
  exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne')).symm

end Weiss.Vary
