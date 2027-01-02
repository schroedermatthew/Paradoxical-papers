import FOne.Penalty
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Converting the penalty estimate into a cell improvement -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne

variable {V : Type*} [Fintype V] {n m b : ℕ} {P s t : ℝ} {N : V → Finset V} {ext : V → Vec m}
    {bd : V → Prop} {A : V → Tests m} {u r : V → Vec m} {a : V → V → Vec m} {d : V → ℝ}

omit [Fintype V] in
theorem weight_nonneg (x : V) : 0 ≤ weight n P N ext bd A b d t u r a x := by
  unfold weight
  positivity

theorem penalty_cap (_hs : 0 < s) (ht : t ≤ s)
    (hp : penalty n P N ext bd A b d s t u r a ≤ 0) (x : V) :
    cost n P N ext A u r a x ≤ d x - t * levy b (bd x) + s/4 := by
  let e := excess n P N ext bd A b d t u r a
  have hx : max (e x) 0 ^ 3 ≤ (s / 4)^3 := by
    refine le_trans (single_le_sum (s := univ) (f := fun x => max (e x) 0 ^ 3)
      (fun _ _ => by positivity) (mem_univ x)) ?_
    have hh : (∑ y, max (e y) 0 ^ 3) - s ^ 2 / 64 * t ≤ 0 := hp
    linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg s)]
  have hh : e x ≤ s / 4 :=
    (le_max_left _ _).trans (((show Odd 3 by decide).strictMono_pow).le_iff_le.mp hx)
  unfold e excess at hh
  linarith

theorem levy_bounds (b : ℕ) (p : Prop) (ht : t ∈ Set.Icc 0 s) :
    - (s * b) ≤ t * levy b p ∧ t * levy b p ≤ s := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hs : 0 ≤ s := le_trans ht₀ ht₁
  have htb : t * b ≤ s * b := mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg b)
  have hn : 0 ≤ t * b := by positivity
  by_cases hp : p <;> simp only [levy, ind, hp, if_true, if_false] <;> constructor <;> linarith

omit [Fintype V] in
theorem positive_cost (hP : Scale n m P) (ht : t ∈ Set.Icc 0 s)
    (hs : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P))
    (hd : ∀ x, trigger P m ≤ d x)
    (x : V) (hw : 0 < weight n P N ext bd A b d t u r a x) :
    (m : ℝ) / (8 * P) ≤ cost n P N ext A u r a x := by
  have hh : 0 < excess n P N ext bd A b d t u r a x := by
    by_contra! he
    simp [weight, max_eq_right he] at hw
  have hb := (levy_bounds b (bd x) ht).2
  have hsb : 0 ≤ s * b := mul_nonneg (ht.1.trans ht.2) (Nat.cast_nonneg _)
  have hπ := hP.pos
  have he : (m : ℝ) / (8 * P) + m / (100 * P) ≤ trigger P m := by
    unfold trigger
    field_simp
    linarith [hP.mpos]
  unfold excess at hh
  linarith [hd x]

theorem upper_cost (hP : Scale n m P) (hs : 0 < s) (ht : t ∈ Set.Icc 0 s)
    (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P))
    (hd : ∀ x, d x ≤ P * m)
    (hp : penalty n P N ext bd A b d s t u r a ≤ 0) (x : V) :
    cost n P N ext A u r a x ≤ 2 * P * m := by
  have h := penalty_cap hs ht.2 hp x
  have hb := (levy_bounds b (bd x) ht).1
  have h₁ : (m : ℝ) / (100 * P) ≤ m := div_le_self hP.mpos.le (by linarith [hP.one])
  have h₂ := mul_le_mul_of_nonneg_right hP.one hP.mpos.le
  linarith [hd x]

theorem weighted_boundary (hP : Scale n m P) (hs : 0 < s) (hlevy : 4 ≤ b * tol P)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : s^2/64 ≤ ∑ x, w x * levy b (bd x)) :
    (∑ x, w x * ind (bd x)) * 4 < tol P * (∑ x, w x) := by
  have hp := hP.pos
  have ha : 0 < tol P := by unfold tol; positivity
  have hx : 0 ≤ ∑ x, w x * ind (bd x) := by
    apply sum_nonneg
    intro x _
    exact mul_nonneg (hw x) (by unfold ind; split <;> norm_num)
  have hh : (∑ x, w x * levy b (bd x)) =
      (∑ x, w x) - b * (∑ x, w x * ind (bd x)) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by unfold levy; ring)
  rw [hh] at ht
  have hwlt : (b : ℝ) * (∑ x, w x * ind (bd x)) < ∑ x, w x :=
    sub_pos.mp (lt_of_lt_of_le (by positivity) ht)
  linarith [mul_lt_mul_of_pos_left hwlt ha, mul_le_mul_of_nonneg_right hlevy hx]

theorem real_pi_box (x : ℝ) (hx : 0 ≤ x ∧ x ≤ π) : |x| ≤ 4 := by
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans Real.pi_lt_four.le

end FOne
