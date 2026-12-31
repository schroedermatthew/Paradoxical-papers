import LampDimension.Descriptions
import LampDimension.Copies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # §3.2. Uniform comparison of the two description counts

Pascal's identity bounds the loss between two radii by the number
of extra layers times the largest layer. -/

noncomputable section
open scoped Classical
namespace LampDimension.Routes


theorem pascal_bound (n j k : ℕ) :
    (n+j).choose (k+1) ≤ n.choose (k+1) + j*(n+j).choose k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ',Nat.succ_mul]
    have b : (n+j).choose k ≤ (n+j+1).choose k := Nat.choose_le_succ (n+j) k
    have c := Nat.mul_le_mul_left j b
    omega

/-- The radial loss is at most ε/8 at the chosen scale. -/
theorem inner_ratio {d r s : ℕ} {ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (scale : 16 * (d:ℝ) * s ≤ ε * r) :
    (1-ε/8) * ((d+(r+2*s)).choose d : ℝ) ≤ (d+r).choose d := by
  let n := d+r
  let j := 2*s
  let k := d-1
  let Z := (n+j).choose d
  let Y := (n+j).choose k
  have kd : k+1=d := by omega
  have first : Z ≤ n.choose d + j*Y := by
    simpa only [kd] using pascal_bound n j k
  have a : (Z:ℝ) ≤ (n.choose d:ℝ) + (j:ℝ)*Y := by exact_mod_cast first
  have b : (Z:ℝ) * d = (Y:ℝ) * ((r:ℝ)+j+1) := by
    have w : Z*d = Y*(r+j+1) := by
      have h := Nat.choose_succ_right_eq (n+j) k
      rw [kd,show n+j-k = r+j+1 by unfold n; omega] at h
      exact h
    exact_mod_cast w
  have p : 0 < (r:ℝ)+j+1 := by positivity
  have scale' : (j:ℝ)*d ≤ (ε/8) * ((r:ℝ)+j+1) := by
    have h : (j:ℝ) = 2*s := by simp [j]
    rw [h]
    linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) s)]
  have loss : (j:ℝ)*Y ≤ ε/8 * Z := by
    apply le_of_mul_le_mul_right _ p
    calc
      _ = (j:ℝ) * ((Y:ℝ) * ((r:ℝ)+j+1)) := by ring
      _ = (j:ℝ) * d * Z := by rw [← b]; ring
      _ ≤ (ε/8) * ((r:ℝ)+j+1) * Z := mul_le_mul_of_nonneg_right scale' (Nat.cast_nonneg _)
      _ = _ := by ring
  rw [← Nat.add_assoc]
  change (1-ε/8)*(Z:ℝ) ≤ (n.choose d:ℝ)
  linarith

/-- Two losses of ε/8 give the required joint bound. -/
theorem desc_ratio {s h m r : ℕ} {ε : ℝ}
    (he : 0 < ε) (le : ε ≤ 1/2) (hm : m = h+2*s)
    (height : 16 * (s:ℝ) ≤ ε*h) (radius : 16 * (dim m:ℝ) * s ≤ ε*r) :
    (1-ε/4) * ((desc m m (r+2*s)).card:ℝ) ≤ (desc m h r).card := by
  have d : 0 < dim m := by unfold dim; omega
  have l := inner_ratio d he radius
  have v : (1-ε/8) * (2*(m:ℝ)+1) ≤ 2*h+1 := by
    rw [hm]
    push_cast
    linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) s)]
  rw [desc_card,desc_card]
  push_cast
  have p : 0 ≤ 1-ε/8 := by linarith
  have q : 1-ε/4 ≤ (1-ε/8)^2 := by nlinarith [sq_nonneg ε]
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw [pow_two,mul_mul_mul_comm]
  exact mul_le_mul v l (mul_nonneg p (Nat.cast_nonneg _)) (by positivity)

end LampDimension.Routes
