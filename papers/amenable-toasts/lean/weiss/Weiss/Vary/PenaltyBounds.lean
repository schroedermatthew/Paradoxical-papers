import Weiss.Vary.Penalty
import FOne.PenaltyBounds

/-! # Converting bounds on the cubic penalty to bounds on the cost -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Scale trigger levy)

namespace Weiss.Vary

variable {V : Type*} [Fintype V] {n m L b : ℕ} {P s t : ℝ} {N : V → Finset V} {ext : V → Vec L}
    {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}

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

omit [Fintype V] in
theorem positive_cost (hP : Scale n m P) (ht : t ∈ Set.Icc 0 s)
    (hs : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P))
    (hd : ∀ x, trigger P m ≤ d x)
    (x : V) (hw : 0 < weight n P N ext bd A b d t u r a x) :
    (m : ℝ) / (8 * P) ≤ cost n P N ext A u r a x := by
  have hh : 0 < excess n P N ext bd A b d t u r a x := by
    by_contra! he
    simp [weight, max_eq_right he] at hw
  have hb := (FOne.levy_bounds b (bd x) ht).2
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
  have hb := (FOne.levy_bounds b (bd x) ht).1
  have h₁ : (m : ℝ) / (100 * P) ≤ m := div_le_self hP.mpos.le (by linarith [hP.one])
  have h₂ := mul_le_mul_of_nonneg_right hP.one hP.mpos.le
  linarith [hd x]

end Weiss.Vary
