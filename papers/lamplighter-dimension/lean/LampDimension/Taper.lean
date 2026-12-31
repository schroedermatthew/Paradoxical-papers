import LampDimension.Nearest
import LampDimension.Transport
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # §5.3. Exponentially decreasing weights on the nearest cells

The proof uses two radii. At distance greater than s/4 the total raw
weight is at most a quarter. Up to s/4 the representative persists after
a short move, and at least three quarters of the weight stays with it.
-/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

def rate (M : ℕ) := Real.log (2*(M:ℝ))

theorem rate_min {M : ℕ} (one : 1 ≤ M) : 1/2 ≤ rate M := by
  have l := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at l
  apply le_trans _ (Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ 2*M by linarith [show (1:ℝ) ≤ M by exact_mod_cast one]))
  linarith

def decay (s M d : ℕ) := Real.exp (-(8*rate M*d)/(s:ℝ))

theorem outside_weight {s M d : ℕ} (pos : 0 < s) (one : 1 ≤ M) (outside : s < 4*d) :
    decay s M d ≤ 1/(4*(M:ℝ)) := by
  have l := rate_min one
  have m : (1:ℝ) ≤ M := by exact_mod_cast one
  have hd : (s:ℝ) ≤ 4*d := by exact_mod_cast outside.le
  apply le_trans (b := Real.exp (-(rate M+rate M)))
  · apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ rate M by linarith)]
  rw [Real.exp_neg,Real.exp_add,rate,Real.exp_log (by positivity),← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem decay_move {s M b d e : ℕ} (pos : 0 < s) (one : 1 ≤ M) (size : e ≤ d+b)
    (budget : 32*rate M*b ≤ s) :
    (3/4:ℝ)*decay s M d ≤ decay s M e := by
  have small : (3/4:ℝ) ≤ Real.exp (-(1/4)) := by
    linarith [Real.add_one_le_exp (-(1/4))]
  apply le_trans (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le)
  unfold decay
  rw [← Real.exp_add,Real.exp_le_exp]
  have l := rate_min one
  have le : (e:ℝ) ≤ d+b := by exact_mod_cast size
  have h : 0 < (s:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ h
  rw [add_mul,div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
  linarith [mul_le_mul_of_nonneg_left le (show 0 ≤ rate M by linarith)]

namespace Cover
variable {s : ℕ} {D : ℝ} {ι : Type} [Fintype ι] (c : Cover s D W ι)

def raw (x : W) (i : ι) :=
  if 2*c.dist x i ≤ s then decay s (Fintype.card ι) (c.dist x i) else 0

def Z (x : W) := ∑ i, c.raw x i

theorem raw_nonneg (x : W) (i : ι) : 0 ≤ c.raw x i := by
  unfold raw
  split
  · exact (Real.exp_pos _).le
  exact le_rfl

theorem Z_min (x : W) : 1 ≤ c.Z x := by
  obtain ⟨i,hi⟩ := c.full x
  have e := single_le_sum (f := c.raw x) (fun j _ => c.raw_nonneg x j) (mem_univ i)
  exact le_trans (by simp [raw,c.dist_zero hi,decay]) e

theorem Z_pos (x : W) : 0 < c.Z x := zero_lt_one.trans_le (c.Z_min x)

def distribution : Assignment ι (s/2+⌊D⌋₊) where
  point := c.anchor
  weight x i := c.raw x i / c.Z x
  nonneg x i := div_nonneg (c.raw_nonneg x i) (c.Z_pos x).le
  total x := by rw [← sum_div]; exact div_self (c.Z_pos x).ne'
  localize := c.localized

variable [Nonempty ι] {x y : W} {b : ℕ}

theorem per_family (pos : 0 < s) (move : short b (y*x⁻¹))
    (budget : 32*rate (Fintype.card ι)*b ≤ s) (order : c.Z y ≤ c.Z x)
    (f : W → ℝ) (test : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (i : ι) :
    c.distribution.weight x i * f (c.anchor x i) -
      c.distribution.weight y i * f (c.anchor y i) ≤
        (1/4:ℝ)*c.distribution.weight x i + 1/(4*(Fintype.card ι:ℝ)) := by
  have one : 1 ≤ Fintype.card ι := Fintype.card_pos
  have m : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have t := test (c.anchor x i)
  have px := c.distribution.nonneg x i
  have py := c.distribution.nonneg y i
  by_cases h : 4*c.dist x i ≤ s
  · have l := rate_min one
    have small : 4*b ≤ s := by
      have e : 4*(b:ℝ) ≤ s := by linarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) b)]
      exact_mod_cast e
    obtain ⟨d,a,e⟩ := c.layer move small i h
    have le : (3/4:ℝ)*c.distribution.weight x i ≤ c.distribution.weight y i := by
      change _ * (c.raw x i / c.Z x) ≤ c.raw y i / c.Z y
      rw [← mul_div_assoc]
      apply div_le_div₀ (c.raw_nonneg y i) _ (c.Z_pos y) order
      rw [raw,raw,ite_eq_left (by omega),ite_eq_left a]
      exact decay_move pos one d budget
    rw [← e]
    linarith [mul_le_mul_of_nonneg_right le t.1,mul_le_mul_of_nonneg_left t.2 px,
      show (0:ℝ) ≤ 1/(4*(Fintype.card ι:ℝ)) by positivity]
  have lo : c.distribution.weight x i ≤ 1/(4*(Fintype.card ι:ℝ)) := by
    apply le_trans (b := c.raw x i)
    · exact div_le_self (c.raw_nonneg _ _) (c.Z_min x)
    unfold raw
    split
    · exact outside_weight pos one (by omega)
    exact le_of_lt (by positivity)
  linarith [mul_le_mul_of_nonneg_left t.2 px,mul_nonneg py (test (c.anchor y i)).1]

end Cover
end LampDimension
