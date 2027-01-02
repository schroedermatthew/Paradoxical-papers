import Weiss.Vary.Virial

/-! # Localized transport with a doubled row budget

The aggregate mass bound gives `4 * m` for the sum over both endpoints.
The resulting transport bound `3 * m / P^2` suffices for the trace estimate. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Scale tol Skew)

namespace Weiss.Vary

variable {V : Type*} [Fintype V] {n m L : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec L}
  {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {w : V → ℝ}

private theorem flux_one_side (s : Scale n m P) (x y b : ℝ)
    (hl : y ^ 2 ≤ x ^ 2) (hb : b ≤ 13 * P) :
    (x^2 - y^2) * b ≤ 1/P^2 * (x^2 + y^2) + P^6 * (x-y)^2 := by
  have hp := s.pos
  have hP : (13:ℝ)^2 * P^2 ≤ P^4 := by
    have hh : (13:ℝ)^2 ≤ P^2 := by gcongr; linarith [s.large]
    simpa only [← pow_add] using mul_le_mul_of_nonneg_right hh (sq_nonneg P)
  have he := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)
  refine he.trans ?_
  field_simp
  have h6 : (13:ℝ)^2 * P^6 ≤ P^8 := by
    simpa only [mul_assoc, ← pow_add] using mul_le_mul_of_nonneg_right hP (pow_pos hp 4).le
  nlinarith only [sq_nonneg (x+y-13*P^3*(x-y)), sq_nonneg (x-y),
    mul_le_mul_of_nonneg_right h6 (sq_nonneg (x-y)), mul_nonneg (pow_pos hp 8).le (sq_nonneg (x-y))]

def effort (Q : V → V → Vec L) (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, (∑ i, Q x y i) * (f x - f y)^2

def transport (Q B : V → V → Vec L) (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ i, Q x y i * (f x)^2 * B x y i

theorem transport_pair (Q B : V → V → Vec L) (f : V → ℝ)
    (hs : ∀ x y i, Q x y i = Q y x i) (hb : Skew B) :
    2 * transport Q B f = ∑ x, ∑ y, ∑ i, Q x y i * ((f x)^2 - (f y)^2) * B x y i := by
  have hs₂ : transport Q B f = ∑ x, ∑ y, ∑ i, Q y x i * (f y)^2 * B y x i :=
    sum_comm
  rw [two_mul]
  conv_lhs => rhs; rw [hs₂]
  unfold transport
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hs y x i, hb y x i]
  ring

theorem pair_mass (Q : V → V → Vec L) (w f : V → ℝ)
    (hs : ∀ x y i, Q x y i = Q y x i) (hr : ∀ x, (∑ y, ∑ i, Q x y i) ≤ 2 * (m : ℝ) * w x)
    (hf : (∑ x, w x * f x ^ 2) = 1) :
    (∑ x, ∑ y, ∑ i, Q x y i * (f x ^ 2 + f y ^ 2)) ≤ 4 * m := by
  have ht : (∑ x, ∑ y, ∑ i, Q x y i * f x ^ 2) ≤ 2 * (m : ℝ) := by
    calc
      _ ≤ ∑ x, 2 * (m : ℝ) * w x * f x ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        simp only [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
      _ = _ := by simp only [mul_assoc, ← mul_sum, hf, mul_one]
  have he : (∑ x, ∑ y, ∑ i, Q x y i * f y ^ 2) = ∑ x, ∑ y, ∑ i, Q x y i * f x ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun i _ => by rw [hs y x i]
  simp only [mul_add, sum_add_distrib, he]
  linarith

namespace Critical
variable (h : Critical n P N ext bd A u r a w)
include h

theorem flux_pair_le (s : Scale n m P) (f : V → ℝ) (hf : ∀ x, bd x → f x = 0)
    (x y : V) (i : Fin L) :
    law P N A u r a w x y i * ((f x)^2 - (f y)^2) * flux u a x y i ≤
      law P N A u r a w x y i * (1/P^2 * ((f x)^2 + (f y)^2) + P^6 * (f x - f y)^2) := by
  rcases (h.law_nonneg x y i).eq_or_lt with hq|hq
  · simp [← hq]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  have hle (j k : V) (hj : 0 < law P N A u r a w j k i) (hg : f k ^ 2 < f j ^ 2) :
      (f j ^ 2 - f k ^ 2) * flux u a j k i ≤
        1/P^2 * (f j ^ 2 + f k ^ 2) + P^6 * (f j - f k)^2 := by
    have hw : 0 < w j := pos_of_mul_pos_left hj (kernel_nonneg ..)
    have hbj : ¬bd j := by
      intro hb
      rw [hf j hb] at hg
      linarith [sq_nonneg (f k)]
    have hi : i ∈ (A j).live := by
      by_contra hn
      simp [law, kernel, hn] at hj
    have he : k ∈ thin N A i j := by
      by_contra hn
      simp [law, kernel, FOne.kernel, hn] at hj
    exact flux_one_side s _ _ _ hg.le (h.flux_upper s hw hbj i hi he)
  rcases lt_trichotomy (f x ^ 2) (f y ^ 2) with hlt|he|hgt
  · have hh := hle y x (by rwa [h.sym]) hlt
    rw [flux_skew h.skew u y x i] at hh
    linarith
  · rw [he, sub_self, zero_mul]
    have := s.pos
    positivity
  · exact hle x y hq hgt

theorem flux_le (s : Scale n m P) (f : V → ℝ) (hf : ∀ x, bd x → f x = 0)
    (h1 : (∑ x, w x * f x ^ 2) = 1)
    (he : effort (law P N A u r a w) f ≤ 10 * tol P * (2 * (m : ℝ))) :
    transport (law P N A u r a w) (flux u a) f ≤ 3 * m / P^2 := by
  let Q := law P N A u r a w
  have hm := pair_mass Q w f h.sym h.law_budget h1
  have hb : 2 * transport Q (flux u a) f ≤
      1/P^2 * (∑ x, ∑ y, ∑ i, Q x y i * (f x ^ 2 + f y ^ 2)) + P^6 * effort Q f := by
    rw [transport_pair Q _ f h.sym (flux_skew h.skew u)]
    unfold effort
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun i _ => ?_
    exact (h.flux_pair_le s f hf x y i).trans (le_of_eq (by dsimp [Q]; ring))
  have hp := s.pos
  have hk : P^6 * (10 * tol P * (2 * (m : ℝ))) ≤ m / P^2 := by
    unfold tol
    have h36 : 10 * 2 ≤ P ^ 36 := by
      calc
        _ ≤ P := by linarith [s.large]
        _ = P ^ 1 := (pow_one P).symm
        _ ≤ _ := pow_le_pow_right₀ s.one (by decide)
    field_simp
    exact mul_le_mul_of_nonneg_right h36 (Nat.cast_nonneg _)
  have ha := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1/P^2 by positivity)
  have hc : P^6 * effort Q f ≤ m / P^2 :=
    le_trans (mul_le_mul_of_nonneg_left he (by positivity)) hk
  have hr : 0 ≤ (m : ℝ) / P^2 := by positivity
  change transport Q _ f ≤ _
  simp only [div_eq_mul_inv] at ha hb hc hr ⊢
  linarith

theorem total_trace (s : Scale n m P) (f : V → ℝ) (hf : ∀ x, bd x → f x = 0)
    (h1 : (∑ x, w x * f x ^ 2) = 1)
    (he : effort (law P N A u r a w) f ≤ 10 * tol P * (2 * (m : ℝ))) :
    (∑ x, ∑ i, w x * curve n (A x) (u x) i * f x ^ 2) ≤ -((m : ℝ) / (16 * P^5)) := by
  let Q := law P N A u r a w
  let B := flux u a
  have hx (x : V) :
      (∑ i, w x * curve n (A x) (u x) i * f x ^ 2) ≤
        -((m : ℝ) / (8 * P^5)) * (w x * f x ^ 2) +
          (1/P^4) * (∑ y, ∑ i, Q x y i * f x ^ 2 * B x y i) := by
    by_cases hbd : bd x
    · simp [hf x hbd]
    rcases (h.nn x).eq_or_lt with hw|hw
    · simp [Q, law, ← hw]
    have eq : (∑ y, ∑ i, Q x y i * f x ^ 2 * B x y i) =
         (∑ y, ∑ i, kernel P N A u r a x y i * B x y i) * (w x * f x ^ 2) := by
      simp only [sum_mul]
      refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
      dsimp [Q, law]; ring
    rw [eq, ← sum_mul, ← mul_sum]
    have hh := mul_le_mul_of_nonneg_right (h.row_trace s hw hbd) (mul_nonneg hw.le (sq_nonneg (f x)))
    dsimp [B]
    linarith
  have ht := sum_le_sum (s := univ) fun x _ => hx x
  rw [sum_add_distrib, ← mul_sum, h1, mul_one, ← mul_sum] at ht
  change _ ≤ _ + _ * transport Q B f at ht
  refine ht.trans ?_
  have hp := s.pos
  have hh : transport Q B f ≤ 3 * m / P^2 := h.flux_le s f hf h1 he
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right s.large s.mpos.le, s.mpos]

end Critical

end Weiss.Vary
