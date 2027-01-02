import Weiss.Vary.Equilibrium
import Weiss.Vary.Heat

/-! # Trace inequality at one interior vertex

The error in the exponential estimate is summed only over live names.
The Fourier part uses the packed trace bound. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Scale Skew jump)

namespace Weiss.Vary

variable {V : Type*} [Fintype V] {n m L : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec L}
  {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {w : V → ℝ}

def flux (u : V → Vec L) (a : V → V → Vec L) (x y : V) (i : Fin L) : ℝ :=
  2 * (a x y i + u y i ^ 2 - u x i ^ 2)

omit [Fintype V] in
theorem flux_skew (ha : Skew a) (u : V → Vec L) : Skew (flux u a) := by
  intro x y i
  unfold flux
  rw [ha x y i]
  ring

private theorem scalar_heat {H B F C G D : ℝ} (s : Scale n m P)
    (hH : 0 ≤ H) (hhigh : (m : ℝ) / (8 * P) ≤ H + B)
    (hC : C - (1/P^4) * D ≤ -H + (m : ℝ)/P^6)
    (hG : B ≤ G + m * (4 / P^7))
    (hF : F = 2*G + D) :
    C ≤ -((m : ℝ) / (8 * P^5)) + (1 / P^4) * F := by
  have hp := s.pos
  have hm := s.mpos
  have hα : 2 * (1/P^4) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [show P ^ 1 ≤ P ^ 4 by gcongr <;> first | exact s.one | norm_num, s.large]
  have hαp : 0 ≤ 1/P^4 := by positivity
  have hlow : (m : ℝ)/(8*P) ≤ H + G + m * (4 / P^7) := by linarith
  have hmain :
      C ≤ (1/P^4) * F - 2 * (1/P^4) * (m/(8*P)) + (m : ℝ)/P^6 +
        2 * (1/P^4) * (m * (4/P^7)) := by
    rw [hF]
    linarith [mul_le_mul_of_nonneg_right hα hH,
      mul_le_mul_of_nonneg_left hlow hαp]
  refine hmain.trans ?_
  have h5 : 1 ≤ P ^ 5 := one_le_pow₀ s.one
  have hh : 80 ≤ P := by linarith [s.large]
  have h6 : 80 * P ^ 5 ≤ P ^ 6 := by
    simpa only [← pow_succ', pow_one] using
      mul_le_mul_of_nonneg_right hh (pow_pos hp 5).le
  field_simp
  linarith [mul_le_mul_of_nonneg_right h5 hm.le, mul_le_mul_of_nonneg_right h6 hm.le]

namespace Critical
variable (h : Critical n P N ext bd A u r a w)
include h

theorem flux_upper (s : Scale n m P) {x y : V} (hx : 0 < w x) (hb : ¬bd x)
    (i : Fin L) (hi : i ∈ (A x).live) (he : y ∈ thin N A i x) : flux u a x y i ≤ 13 * P := by
  have hy : u y i ^ 2 ≤ 4 ^ 2 := sq_le_sq.mpr (by simpa using h.box y i)
  unfold flux
  linarith [h.skew_bound s hx hb i hi he, sq_nonneg (u x i), s.large]

theorem local_slope {x : V} (hx : 0 < w x) (hb : ¬bd x) (i : Fin L) :
    slope n (A x) (u x) i =
      -(∑ y, kernel P N A u r a x y i * (2 * jump u x y i)) := by
  have hg := h.grad x hb i
  simp only [law, mul_assoc, ← mul_sum] at hg
  apply mul_left_cancel₀ hx.ne'
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left hg

theorem row_trace (s : Scale n m P) {x : V} (hx : 0 < w x) (hb : ¬bd x) :
    (∑ i, curve n (A x) (u x) i) ≤
      -((m : ℝ) / (8 * P ^ 5)) +
      (1 / P ^ 4) * (∑ y, ∑ i, kernel P N A u r a x y i * flux u a x y i) := by
  let G := fun i y => kernel P N A u r a x y i * ((u x i - u y i)^2 + a x y i)
  apply scalar_heat (G := ∑ i, ∑ y, G i y) s (heat_nonneg ..) (h.high x hx)
    (heat_trace s (A x) (u x) (h.box x))
  · have hp := s.pos
    have he : (∑ i, (bill P N ext A u r a x i - ∑ y, G i y)) ≤
        2 * (m : ℝ) * (2 / P^7) := by
      apply (A x).live_sum (by positivity)
      · intro i
        by_cases hi : i ∈ (A x).live
        · exact sub_le_iff_le_add'.mpr (h.gibbs s hx hb i hi)
        · simp [G, bill, kernel, hi]; positivity
      · intro i hi
        simp [G, bill, kernel, hi]
    rw [sum_sub_distrib] at he
    unfold G at he ⊢
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  · rw [sum_comm, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [h.local_slope hx hb i, neg_mul, ← sub_eq_add_neg, sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    unfold G flux jump
    ring

end Critical

end Weiss.Vary
