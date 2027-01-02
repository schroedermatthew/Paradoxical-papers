/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import Weiss.Vary.Flux
import Weiss.Vary.Localize

/-! # A direction of negative curvature with varying live sets

The spectral argument uses the real row budget `2 * m`. The trace comes
from the `m` slots in each local chart. The slack in the original scale
absorbs this factor of two. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (ind Vec Scale rate tol Skew jump tangent acceleration)

namespace Weiss.Vary

variable {V : Type*} [Fintype V] {n m L : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec L}
  {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {w : V → ℝ}

private theorem acceleration_le {P c d z : ℝ} (hP : 1 ≤ rate P) (hc : |c| ≤ 16)
    (p : Prop) :
    ((if p then 2*d^2 else 0) + rate P * ((if p then c*d else 0) + z)^2) ≤
      520 * rate P * (if p then d^2 else 0) + 2 * rate P * z^2 := by
  have hp : 0 ≤ rate P := by linarith
  by_cases he : p
  · simp only [if_pos he]
    have hs : (c*d)^2 ≤ 256*d^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by linarith [sq_le_sq.mpr (show |c| ≤ |(16 : ℝ)| by simpa using hc)]) (sq_nonneg _)
    have hh : (c*d + z)^2 ≤ 512*d^2 + 2*z^2 := by linarith [sq_nonneg (c*d-z)]
    linarith [mul_le_mul_of_nonneg_left hh hp,
      mul_le_mul_of_nonneg_right hP (sq_nonneg d), sq_nonneg d]
  · simp only [if_neg he, zero_add, mul_zero]
    linarith [mul_nonneg hp (sq_nonneg z)]

set_option maxRecDepth 8000 in
private theorem stability_scalar (s : Scale n m P) :
    -((m : ℝ) / (16 * P^5)) + 520 * rate P * (10 * tol P * (2 * (m : ℝ))) +
        2 * rate P * (100000 / tol P ^ 2 + 3000 * tol P * (2 * (m : ℝ))) < 0 := by
  have hp := s.pos
  have hm := s.mpos
  have h32 : (4000000 : ℝ) < P ^ 31 := by
    calc
      _ < P^2 := by nlinarith [s.large]
      _ ≤ _ := pow_le_pow_right₀ s.one (by decide)
  have h58 : (8000000:ℝ) < P ^ 59 := by
    calc
      _ < P^2 := by nlinarith [s.large]
      _ ≤ _ := pow_le_pow_right₀ s.one (by decide)
  have hhi : 8000000 * P^101 < (m : ℝ) := by
    have h1 : 8000000 * P^101 < P^59 * P^101 := mul_lt_mul_of_pos_right h58 (pow_pos hp _)
    have h2 : P^59 * P^101 = P^160 := by rw [← pow_add]
    exact (h1.trans_eq h2).trans_le s.size
  have hx : 8000000 * P^132 < (m : ℝ) * P^31 := by
    simpa only [mul_assoc, ← pow_add] using mul_lt_mul_of_pos_right hhi (pow_pos hp 31)
  unfold rate tol
  field_simp
  linarith [mul_lt_mul_of_pos_left h32 hm, mul_pos hm (pow_pos hp 31)]

namespace Critical
variable (h : Critical n P N ext bd A u r a w)
include h

theorem block_first (f : V → ℝ) (l : V → V → Vec L) (j : Fin L)
    (hf : ∀ x, bd x → f x = 0)
    (hl : ∀ x, (∑ y, ∑ i, law P N A u r a w x y i * l x y i) =
        ∑ y, law P N A u r a w x y j * jump u x y j * (f x + f y))
    (x : V) : dRow n A u w (law P N A u r a w) j f l x = 0 := by
  let Q := law P N A u r a w
  have he : (∑ y, ∑ i, Q x y i * tangent u j f l x y i) =
      (∑ y, Q x y j * (2 * jump u x y j)) * f x := by
    have hc (y : V) : (∑ i, Q x y i * tangent u j f l x y i) =
        Q x y j * (jump u x y j * (f x - f y)) + ∑ i, Q x y i * l x y i := by
      simp [tangent, mul_add, mul_ite, sum_add_distrib]
    have hll : (∑ y, ∑ i, Q x y i * l x y i) =
        ∑ y, Q x y j * jump u x y j * (f x + f y) := hl x
    simp_rw [hc]
    rw [sum_add_distrib, hll, ← sum_add_distrib, sum_mul]
    exact sum_congr rfl (fun y _ => by ring)
  unfold dRow
  rw [he, ← add_mul]
  by_cases hb : bd x
  · rw [hf x hb, mul_zero]
  · rw [show w x * slope n (A x) (u x) j + (∑ y, Q x y j * (2 * jump u x y j)) = 0 from
      h.grad x hb j, zero_mul]

theorem curvature_le (s : Scale n m P) (f : V → ℝ) (l : Fin L → V → V → Vec L) :
    (∑ j, ∑ x, ∑ y, ∑ i, law P N A u r a w x y i * acceleration P u j f (l j) x y i)
      ≤ 520 * rate P * effort (law P N A u r a w) f +
          2 * rate P * (∑ j, ∑ x, ∑ y, ∑ i, law P N A u r a w x y i * (l j x y i)^2) := by
  let Q := law P N A u r a w
  have hr : 1 ≤ rate P := one_le_pow₀ s.one
  have hid : effort Q f =
      ∑ j, ∑ x, ∑ y, ∑ i, Q x y i * (if i = j then (f x - f y)^2 else 0) := by
    have h1 (x y : V) : (∑ i, Q x y i) * (f x - f y)^2 =
        ∑ j, ∑ i, Q x y i * (if i = j then (f x - f y)^2 else 0) := by
      rw [sum_mul]; simp [mul_ite]
    unfold effort
    simp_rw [h1]
    rw [sum_comm (f := fun j x => ∑ y, ∑ i, Q x y i * (if i = j then (f x - f y)^2 else 0))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hid]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
    sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (acceleration_le (d := f x - f y) (z := l j x y i) hr (h.jump_le x y i) (i = j))
      (h.law_nonneg x y i)
  by_cases hij : i = j <;> simp only [Q, acceleration, tangent, hij, if_true, if_false] at hh ⊢ <;>
    exact hh.trans (le_of_eq (by ring))

theorem impossible (s : Scale n m P) : False := by
  let Q := law P N A u r a w
  let T : Set V := {x | 0 < w x ∧ ¬ bd x}
  have hbound : (∑ x, w x * ind (x ∉ T)) * 4 < tol P * (∑ x, w x) := by
    have he (x : V) : w x * ind (x ∉ T) = w x * ind (bd x) := by
      rcases (h.nn x).eq_or_lt with hz|hp
      · simp [← hz]
      · simp [T, hp]
    simp_rw [he]
    exact h.small
  have : Nonempty V := by
    by_contra! he
    simp at hbound
  have hc : Skew (jump u) := by
    intro x y i
    unfold jump
    ring
  have ht : 0 < tol P := by have := s.pos; unfold tol; positivity
  have ht1 : tol P ≤ 1 := div_le_self zero_le_one (one_le_pow₀ s.one)
  obtain ⟨f,l,hf,h1,he,hl,hrow,he'⟩ := localized_test (mul_pos two_pos s.mpos) w Q (jump u)
    h.nn h.law_nonneg h.sym h.law_sum h.law_budget hc h.jump_le (tol P) ht ht1 T (fun _ hx => hx.1) hbound
  have hbd (x : V) (hx : bd x) : f x = 0 := hf x (fun hh => hh.2 hx)
  have hpos : 0 ≤ ∑ j, ∑ x, ddRow n P A u w Q j f (l j) x :=
    sum_nonneg fun j _ =>
      h.stable j f (l j) hbd (hl j) (h.block_first f (l j) j hbd (hrow j))
  simp only [ddRow, sum_add_distrib] at hpos
  rw [sum_comm (f := fun j x => w x * curve n (A x) (u x) j * f x ^ 2)] at hpos
  have hupper := add_le_add (h.total_trace s f hbd h1 he) (h.curvature_le s f l)
  have hp := s.rate_pos
  have haux := add_le_add
    (mul_le_mul_of_nonneg_left he (show 0 ≤ 520 * rate P by positivity))
    (mul_le_mul_of_nonneg_left he' (show 0 ≤ 2 * rate P by positivity))
  change 520 * rate P * effort Q f + _ ≤ _ at haux
  have hfinal := (hpos.trans hupper).trans (add_le_add le_rfl haux)
  rw [← add_assoc] at hfinal
  exact (stability_scalar s).not_ge hfinal

end Critical

end Weiss.Vary
