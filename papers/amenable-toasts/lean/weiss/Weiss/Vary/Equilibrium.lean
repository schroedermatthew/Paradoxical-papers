import Weiss.Vary.Bill
import Weiss.Vary.Critical

/-! # Bounds on rows and skew corrections

At most `2 * m` names contribute to the row mass at any vertex. On each
edge the `m` common names suffice to average the log ratio of the weights. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Scale rate jump tangent)

namespace Weiss.Vary

variable {V : Type*} [Fintype V] {n m L : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec L}
  {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {w : V → ℝ}

namespace Critical
variable (h : Critical n P N ext bd A u r a w)
include h

theorem law_nonneg (x y : V) (i : Fin L) : 0 ≤ law P N A u r a w x y i :=
  mul_nonneg (h.nn _) (kernel_nonneg ..)

theorem kernel_le (x : V) (hx : 0 < w x) (i : Fin L) :
    (∑ y, kernel P N A u r a x y i) ≤ 1 := by
  by_cases hi : i ∈ (A x).live
  case neg => simp [kernel, hi]
  rw [← h.row x hx i hi]
  exact le_add_of_nonneg_left (mul_nonneg (h.cell.nonneg x i) (exp_pos _).le)

theorem law_sum (x : V) (i : Fin L) : (∑ y, law P N A u r a w x y i) ≤ w x := by
  simp only [law, ← mul_sum]
  rcases (h.nn x).eq_or_lt with hw|hw
  · simp [← hw]
  · exact mul_le_of_le_one_right hw.le (h.kernel_le x hw i)

theorem law_budget (x : V) :
    (∑ y, ∑ i, law P N A u r a w x y i) ≤ 2 * (m : ℝ) * w x := by
  rw [sum_comm]
  exact (A x).live_sum (h.nn x) (h.law_sum x) (by intro i hi; simp [law, kernel, hi])

theorem kernel_one (x : V) (hx : 0 < w x) (hb : ¬bd x) (i : Fin L)
    (hi : i ∈ (A x).live) :
    (∑ y, kernel P N A u r a x y i) = 1 := by
  simpa only [h.cell.inside x hb i, zero_mul, zero_add] using h.row x hx i hi

theorem norm_bill (x : V) (hx : 0 < w x) (i : Fin L) (hi : i ∈ (A x).live) :
    bill P N ext A u r a x i = r x i + 1 / rate P := by
  have hr := h.row x hx i hi
  simp only [kernel, if_pos hi, FOne.kernel_sum] at hr
  rw [bill, if_pos hi, FOne.bill, hr]

theorem rate_bound (s : Scale n m P) (x y : V) (hx : 0 < w x)
    (i : Fin L) (hi : i ∈ (A x).live) (he : y ∈ thin N A i x) :
    (u x i - u y i)^2 + a x y i ≤ r x i := by
  have hk : kernel P N A u r a x y i ≤ 1 :=
    (single_le_sum (f := fun z => kernel P N A u r a x z i)
        (fun _ _ => kernel_nonneg ..) (mem_univ y)).trans (h.kernel_le x hx i)
  rw [kernel, if_pos hi, FOne.kernel, if_pos he, Real.exp_le_one_iff] at hk
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hk s.rate_pos)

theorem r_nonneg (s : Scale n m P) (x : V) (hx : 0 < w x) (i : Fin L)
    (hi : i ∈ (A x).live) :
    0 ≤ r x i := by
  simpa [h.skew.diag] using h.rate_bound s x x hx i hi ((thin_cell h.cell A i).refl x)

theorem adjacent_pos {x y : V} (hx : 0 < w x)
    (i : Fin L) (hi : i ∈ (A x).live) (he : y ∈ thin N A i x) : 0 < w y := by
  have hh : 0 < law P N A u r a w x y i := by
    rw [law, kernel, if_pos hi, FOne.kernel, if_pos he]
    exact mul_pos hx (exp_pos _)
  rw [h.sym, law] at hh
  exact pos_of_mul_pos_left hh (kernel_nonneg ..)

theorem sum_r (s : Scale n m P) (x : V) :
    (∑ i ∈ (A x).core, r x i) ≤ 2 * P * m := by
  refine le_trans ?_ (h.bound x)
  apply le_add_of_nonneg_of_le (heat_nonneg ..)
  refine le_trans (sum_le_sum (s := (A x).core) fun i hi =>
    r_le h.cell s.pos A u r a x i ((A x).core_live hi)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    bill_nonneg h.cell s.pos h.skew A u r x i

theorem log_ratio (_s : Scale n m P) {x y : V} (hx : 0 < w x)
    (i : Fin L) (hi : i ∈ (A x).live) (he : y ∈ thin N A i x) :
    log (w y) - log (w x) = rate P * (2 * a x y i - r x i + r y i) := by
  have hy := h.adjacent_pos hx i hi he
  have hj := (mem_filter.mp he).2.mp hi
  have hq := congrArg Real.log (h.sym x y i)
  simp only [law, kernel, if_pos hi, if_pos hj, FOne.kernel, if_pos he,
    if_pos ((thin_cell h.cell A i).symm x y he),
    Real.log_mul hx.ne' (exp_pos _).ne', Real.log_mul hy.ne' (exp_pos _).ne', Real.log_exp] at hq
  rw [h.skew y x i] at hq
  linarith

/-- On every retained edge the log ratio is the same for all common names.
Summing their radius bounds controls each individual live correction. -/
theorem common_bound (s : Scale n m P) {x y : V} (hx : 0 < w x)
    (i : Fin L) (hi : i ∈ (A x).live) (he : y ∈ thin N A i x) : 2 * a x y i - r x i + r y i ≤ 4 * P := by
  have hb (j : Fin L) (hj : j ∈ (A x).core) :
      2 * a x y i - r x i + r y i ≤ r x j + r y j := by
    have h1 := (A x).core_live hj
    have h2 := (A y).core_live hj
    have hed : y ∈ thin N A j x :=
      mem_filter.mpr ⟨(mem_filter.mp he).1, iff_of_true h1 h2⟩
    have heq : 2 * a x y i - r x i + r y i = 2 * a x y j - r x j + r y j :=
      mul_left_cancel₀ s.rate_pos.ne'
        ((h.log_ratio s hx i hi he).symm.trans (h.log_ratio s hx j h1 hed))
    rw [heq]
    linarith [h.rate_bound s x y hx j h1 hed, sq_nonneg (u x j - u y j)]
  have hh := sum_le_sum hb
  rw [sum_const, Chart.card_core, nsmul_eq_mul, sum_add_distrib] at hh
  apply le_of_mul_le_mul_left _ s.mpos
  have hy : (∑ j ∈ (A x).core, r y j) ≤ 2 * P * m := h.sum_r s y
  linarith [h.sum_r s x]

/-- The tangent line inequality for exp pays for the whole row with a loss
bounded by the logarithm of the degree. -/
theorem gibbs (s : Scale n m P) {x : V} (hx : 0 < w x) (hb : ¬bd x) (i : Fin L)
    (hi : i ∈ (A x).live) :
    bill P N ext A u r a x i ≤ (∑ y, kernel P N A u r a x y i *
      ((u x i - u y i)^2 + a x y i)) + 2/P^7 := by
  let g := fun y => (u x i - u y i)^2 + a x y i
  let K := fun y => kernel P N A u r a x y i
  have hK : (∑ y, K y) = 1 := h.kernel_one x hx hb i hi
  have hpt (y : V) :
      K y * (1 + rate P * r x i - P) - rate P * (K y * g y) ≤
      if y ∈ thin N A i x then exp (-P) else 0 := by
    by_cases hy : y ∈ thin N A i x
    · rw [if_pos hy]
      let t := rate P * (g y - r x i)
      have hK' : K y = exp t := by simp only [K, kernel, if_pos hi, FOne.kernel, if_pos hy]; rfl
      rw [hK']
      calc
        _ = exp t * (-P - t + 1) := by dsimp [t]; ring
        _ ≤ exp t * exp (-P - t) := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
    · simp [K, kernel, FOne.kernel, hy]
  have hs := sum_le_sum (s := univ) fun y _ => hpt y
  rw [sum_sub_distrib, ← sum_mul, hK, one_mul, ← mul_sum, ← sum_filter] at hs
  have hfil : univ.filter (fun y => y ∈ thin N A i x) = thin N A i x := by ext; simp
  rw [hfil, sum_const, nsmul_eq_mul] at hs
  have hdeg : ((thin N A i x).card : ℝ) * exp (-P) ≤ 1 := by
    simpa [← exp_add] using mul_le_mul_of_nonneg_right ((thin_cell h.cell A i).degree x) (exp_pos (-P)).le
  rw [h.norm_bill x hx i hi]
  change r x i + 1 / rate P ≤ (∑ y, K y * g y) + 2 / P^7
  apply le_of_mul_le_mul_left _ s.rate_pos
  have he : rate P * (2 / P^7) = 2 * P := by
    have := s.pos
    unfold rate
    field_simp
  rw [mul_add, mul_one_div_cancel s.rate_pos.ne', mul_add, he]
  linarith [s.one]

theorem diff (x y : V) (i : Fin L) : |u x i - u y i| ≤ 8 :=
  (abs_sub _ _).trans (by linarith [h.box x i, h.box y i])

theorem jump_le (x y : V) (i : Fin L) : |jump u x y i| ≤ 16 := by
  rw [jump, abs_mul, abs_of_pos two_pos]
  linarith [h.diff x y i]

theorem bill_bound (s : Scale n m P) {x : V} (hx : 0 < w x) (hb : ¬bd x)
    (i : Fin L) (hi : i ∈ (A x).live) : bill P N ext A u r a x i ≤ 6 * P := by
  have he (y : V) :
      kernel P N A u r a x y i * ((u x i - u y i)^2 + a x y i) ≤
      kernel P N A u r a x y i * (64 + r x i/2 + 2*P) := by
    by_cases hy : y ∈ thin N A i x
    · apply mul_le_mul_of_nonneg_left _ (kernel_nonneg ..)
      have hsq : (u x i - u y i)^2 ≤ 8^2 := sq_le_sq.mpr (by
        simpa using h.diff x y i)
      linarith [h.common_bound s hx i hi hy,
        h.r_nonneg s y (h.adjacent_pos hx i hi hy) i ((mem_filter.mp hy).2.mp hi)]
    · simp [kernel, FOne.kernel, hy]
  have hh := sum_le_sum (s := univ) (fun y _ => he y)
  rw [← sum_mul, h.kernel_one x hx hb i hi, one_mul] at hh
  have hsmall : 2 / P^7 ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ s.one)
  linarith [h.gibbs s hx hb i hi, r_le h.cell s.pos A u r a x i hi, s.large]

theorem skew_bound (s : Scale n m P) {x y : V}
    (hx : 0 < w x) (hb : ¬bd x)
    (i : Fin L) (hi : i ∈ (A x).live) (he : y ∈ thin N A i x) : a x y i ≤ 6 * P :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _))
    ((bill_ge h.cell s.pos A u r a hi he).trans (h.bill_bound s hx hb i hi))

end Critical

end Weiss.Vary
