import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum.BigOperators
import Paper11.BlockWeights
import Paper11.DCount

/-!
# Paper 11, Corollary 8 (Section 6.2): the sums over the slices

The marks are numbered by `r(2) = 0`, `r(2 t + 1) = t`, `r(2 t + 2) = -t`. As in Section 5 we count from zero: the index `n` here is the index `n + 2` of the
text. The masses `χ (r n) / d` have a rational sum and a rational first moment, so they can serve as the masses of the cycles in Lemma 6.
-/

namespace Paper11

open Finset

/-- The mark with the number `n + 2`. -/
def markNo (n : ℕ) : ℤ := if n % 2 = 1 then ((n + 1) / 2 : ℕ) else -((n / 2 : ℕ) : ℤ)

theorem markNo_even (t : ℕ) : markNo (2 * t) = -(t : ℤ) := by
  rw [markNo, ite_eq_right (by omega), show 2 * t / 2 = t by omega]

theorem markNo_odd (t : ℕ) : markNo (2 * t + 1) = (t + 1 : ℕ) := by
  rw [markNo, ite_eq_left (by omega), show (2 * t + 1 + 1) / 2 = t + 1 by omega]

/-- The numbering is a bijection. -/
def markEquiv : ℕ ≃ ℤ where
  toFun := markNo
  invFun r := if 0 < r then 2 * r.toNat - 1 else 2 * (-r).toNat
  left_inv n := by
    dsimp only
    rw [markNo]; split_ifs <;> omega
  right_inv r := by
    dsimp only
    rw [markNo]; split_ifs <;> omega

theorem markNo_injective : Function.Injective markNo := markEquiv.injective
theorem exists_markNo (r : ℤ) : ∃ n, markNo n = r := markEquiv.surjective r

/-- The number of a mark grows with the mark. -/
theorem lt_abs_markNo {b : ℤ} {n : ℕ} (h : 2 * b + 1 < n) : b < |markNo n| := by
  rw [markNo]; split_ifs
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_neg, abs_of_nonneg (by positivity)]; omega

/-- The value of the sum of the numbers `(a t + b) χ(t)` over `t ≥ 0`: a finite part and a geometric tail. -/
def tailSum (d : ℕ) (a b : ℚ) : ℚ := ∑ t ∈ range (d - 1), (a * t + b) * χ d t + χ d (d - 1 : ℕ) * ((a * (d - 1 : ℕ) + b) * (9 / 8) + a * (9 / 64))

theorem χ_tail {d : ℕ} (hd : 1 ≤ d) (s : ℕ) : χ d ((s + (d - 1) : ℕ) : ℤ) = χ d (d - 1 : ℕ) * (1 / 9) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : (((s + 1 + (d - 1) : ℕ) : ℤ)) = ((s + (d - 1) : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [h1, χ_succ (by push_cast [Nat.cast_sub hd]; linarith [s.cast_nonneg (α := ℤ)]), ih, pow_succ]; ring

theorem hasSum_tailSum {d : ℕ} (hd : 1 ≤ d) (a b : ℚ) : HasSum (fun t : ℕ => ((a : ℝ) * t + b) * χ d t) (tailSum d a b) := by
  have h1 := hasSum_nine
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 9) ^ n) (9 / 64) := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 : ℝ) / 9) (by rw [Real.norm_of_nonneg] <;> norm_num)
    rwa [show (1 : ℝ) / 9 / (1 - 1 / 9) ^ 2 = 9 / 64 by norm_num] at h
  have h3 : HasSum (fun s : ℕ => ((a : ℝ) * ((s + (d - 1) : ℕ) : ℝ) + b) * χ d ((s + (d - 1) : ℕ) : ℤ))
      (χ d (d - 1 : ℕ) * ((a * (d - 1 : ℕ) + b) * (9 / 8) + a * (9 / 64))) := by
    refine (((h1.mul_left ((a : ℝ) * (d - 1 : ℕ) + b)).add (h2.mul_left (a : ℝ))).mul_left (χ d (d - 1 : ℕ) : ℝ)).congr_fun fun s => ?_
    rw [χ_tail hd]; push_cast; ring
  have h4 := (hasSum_nat_add_iff (f := fun t : ℕ => ((a : ℝ) * t + b) * χ d t) (d - 1)).1 h3
  convert h4 using 1
  rw [tailSum]; push_cast; ring

/-- **The bracket `Σ_d` of Corollary 8**, `2 χ(0) + Σ_{t ≥ 1} (8 t + 2) χ(t)`. -/
def bracket (d : ℕ) : ℚ := tailSum d 8 2

theorem hasSum_bracket {d : ℕ} (hd : 1 ≤ d) : HasSum (fun t : ℕ => (8 * ((t + 1 : ℕ) : ℝ) + 2) * χ d (t + 1 : ℕ)) (bracket d - 2 * χ d 0) := by
  have h1 := hasSum_tailSum hd 8 2
  have h2 := (hasSum_nat_add_iff' (f := fun t : ℕ => (((8 : ℚ) : ℝ) * t + (2 : ℚ)) * χ d t) 1).2 h1
  rw [sum_range_one] at h2
  convert h2 using 1
  · funext t; push_cast; ring
  · rw [bracket]; push_cast; ring

/-- **Corollary 8.** The masses of the slices have the sum `d`, and the numbers `2 n - 2` have the average value `Σ_d`. -/
theorem hasSum_slices {d : ℕ} (hd : 1 ≤ d) :
    HasSum (fun n => (χ d (markNo n) : ℝ)) d ∧ HasSum (fun n : ℕ => (χ d (markNo n) : ℝ) * (n + 2)) (bracket d / 2 + d : ℚ) ∧
      HasSum (fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * χ d (markNo n)) (bracket d) := by
  have h1 : HasSum (fun n => (χ d (markNo n) : ℝ)) d := (markEquiv.hasSum_iff (f := fun r => (χ d r : ℝ))).2 (hasSum_χ d)
  have h2 : HasSum (fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * χ d (markNo n)) (bracket d) := by
    have h3 := hasSum_tailSum hd 4 2
    have h4 := (hasSum_nat_add_iff' (f := fun t : ℕ => (((4 : ℚ) : ℝ) * t + (0 : ℚ)) * χ d t) 1).2 (hasSum_tailSum hd 4 0)
    have h5 : HasSum (fun k : ℕ => (2 * (((2 * k : ℕ) : ℝ) + 2) - 2) * χ d (markNo (2 * k))) (tailSum d 4 2) := h3.congr_fun fun k => by
      rw [markNo_even, χ_symm]; push_cast; ring
    have h6 : HasSum (fun k : ℕ => (2 * (((2 * k + 1 : ℕ) : ℝ) + 2) - 2) * χ d (markNo (2 * k + 1))) (tailSum d 4 0) := by
      convert h4 using 1
      · funext k; rw [markNo_odd]; push_cast; ring
      · rw [sum_range_one]; push_cast; ring
    have h7 := HasSum.even_add_odd (f := fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * χ d (markNo n)) h5 h6
    convert h7 using 1
    have h8 : bracket d = tailSum d 4 2 + tailSum d 4 0 := by
      rw [bracket, tailSum, tailSum, tailSum]
      rw [show ∑ t ∈ range (d - 1), (8 * (t : ℚ) + 2) * χ d t = ∑ t ∈ range (d - 1), (4 * (t : ℚ) + 2) * χ d t + ∑ t ∈ range (d - 1), (4 * (t : ℚ) + 0) * χ d t by
        rw [← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring]
      ring
    rw [h8]; push_cast; ring
  refine ⟨h1, ?_, h2⟩
  have h3 := (h2.div_const 2).add h1
  have h4 : ((bracket d / 2 + d : ℚ) : ℝ) = (bracket d : ℝ) / 2 + d := by push_cast; ring
  rw [h4]
  exact h3.congr_fun fun n => by ring

theorem bracket_pos {d : ℕ} (hd : 1 ≤ d) : 0 < bracket d := by
  have h1 : (0 : ℚ) ≤ ∑ t ∈ range (d - 1), (8 * (t : ℚ) + 2) * χ d t := sum_nonneg fun t _ => mul_nonneg (by positivity) (χ_pos (by omega) _).le
  have h2 := χ_pos (d := d) (by omega) (d - 1 : ℕ)
  rw [bracket, tailSum]
  positivity

/-- **The values of the bracket** for `d = 3, 4, 5, 6`. -/
theorem bracket_values : bracket 3 = 1177 / 90 ∧ bracket 4 = 1790 / 81 ∧ bracket 5 = 25207 / 810 ∧ bracket 6 = 32165 / 729 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [bracket, tailSum, χ, β, blockSum, sum_range_succ, Fin.sum_univ_succ]

end Paper11
