import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FinCases

/-!
# Paper 11, Lemma 10 (Section 6.4): the weights of the blocks

The block with the index `k` consists of the marks `k, …, k + h`, where `h = d - 1`. Its weight is `β k = 3^(-|2 k + h|) / S`, with `S = 5/4` for odd `d`
and `S = 3/4` for even `d`. The number `χ r` is the total weight of the blocks that contain the mark `r`.
-/

namespace Paper11

open Finset

/-- The normalizing constant `S_d`. -/
def blockSum (d : ℕ) : ℚ := if d % 2 = 1 then 5 / 4 else 3 / 4

theorem blockSum_pos (d : ℕ) : 0 < blockSum d := by rw [blockSum]; split_ifs <;> norm_num

/-- The weight of the block with the index `k`. -/
def β (d : ℕ) (k : ℤ) : ℚ := (1 / 3) ^ (2 * k + (d - 1 : ℤ)).natAbs / blockSum d

/-- The total weight of the blocks that contain the mark `r`. -/
def χ (d : ℕ) (r : ℤ) : ℚ := ∑ p : Fin d, β d (r - (p : ℕ))

theorem β_pos (d : ℕ) (k : ℤ) : 0 < β d k := div_pos (by positivity) (blockSum_pos d)

theorem χ_pos {d : ℕ} (hd : 0 < d) (r : ℤ) : 0 < χ d r :=
  sum_pos (fun _ _ => β_pos d _) ⟨⟨0, hd⟩, mem_univ _⟩

/-- **Lemma 10.** The weights are symmetric. -/
theorem β_symm (d : ℕ) (k : ℤ) : β d (-k - (d - 1)) = β d k := by
  rw [β, β]
  congr 2
  have h : 2 * (-k - ((d : ℤ) - 1)) + ((d : ℤ) - 1) = -(2 * k + ((d : ℤ) - 1)) := by ring
  rw [h, Int.natAbs_neg]

/-- **Lemma 10.** -/
theorem χ_symm (d : ℕ) (r : ℤ) : χ d (-r) = χ d r := by
  rw [χ, χ, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun p _ => ?_
  rw [← β_symm d (r - (p : ℕ))]
  congr 1
  have h1 : ((Fin.revPerm p : Fin d) : ℕ) = d - 1 - p := by rw [Fin.revPerm_apply, Fin.val_rev]; omega
  have h2 := p.2
  rw [h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- **Lemma 10.** Beyond the first `h` marks the weights decrease by the factor `9`. -/
theorem χ_succ {d : ℕ} {r : ℤ} (hr : (d : ℤ) - 1 ≤ r) : χ d (r + 1) = χ d r / 9 := by
  rw [χ, χ, Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  have h1 := p.2
  have h2 : (2 * (r + 1 - (p : ℕ)) + ((d : ℤ) - 1)).natAbs = (2 * (r - (p : ℕ)) + ((d : ℤ) - 1)).natAbs + 2 := by omega
  rw [β, β, h2, pow_add]
  ring

theorem hasSum_nine : HasSum (fun n : ℕ => ((1 : ℝ) / 9) ^ n) (9 / 8) := by
  have h := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  rwa [show (1 - (1 : ℝ) / 9)⁻¹ = 9 / 8 by norm_num] at h

/-- The sum over the odd integers. -/
theorem hasSum_odd : HasSum (fun n : ℤ => ((1 : ℝ) / 3) ^ (2 * n + 1).natAbs) (3 / 4) := by
  have h4 : ∀ n : ℕ, ((1 : ℝ) / 3) ^ (2 * n + 1) = 1 / 3 * (1 / 9) ^ n := fun n => by
    rw [pow_succ, pow_mul, show ((1 : ℝ) / 3) ^ 2 = 1 / 9 by norm_num, mul_comm]
  have h1 : HasSum (fun n : ℕ => ((1 : ℝ) / 3) ^ (2 * n + 1)) (3 / 8) := by
    simp only [h4]
    rw [show (3 : ℝ) / 8 = 1 / 3 * (9 / 8) by norm_num]
    exact hasSum_nine.mul_left _
  have h2 : HasSum (fun n : ℕ => ((1 : ℝ) / 3) ^ (2 * (n : ℤ) + 1).natAbs) (3 / 8) :=
    h1.congr_fun fun n => by rw [show (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 by omega]
  have h3 : HasSum (fun n : ℕ => ((1 : ℝ) / 3) ^ (2 * (-((n : ℤ) + 1)) + 1).natAbs) (3 / 8) :=
    h1.congr_fun fun n => by rw [show (2 * (-((n : ℤ) + 1)) + 1).natAbs = 2 * n + 1 by omega]
  rw [show (3 : ℝ) / 4 = 3 / 8 + 3 / 8 by norm_num]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => ((1 : ℝ) / 3) ^ (2 * n + 1).natAbs) h2 h3

/-- The sum over the even integers. -/
theorem hasSum_even : HasSum (fun n : ℤ => ((1 : ℝ) / 3) ^ (2 * n).natAbs) (5 / 4) := by
  have h4 : ∀ n : ℕ, ((1 : ℝ) / 3) ^ (2 * n) = (1 / 9) ^ n := fun n => by rw [pow_mul, show ((1 : ℝ) / 3) ^ 2 = 1 / 9 by norm_num]
  have h2 : HasSum (fun n : ℕ => ((1 : ℝ) / 3) ^ (2 * (n : ℤ)).natAbs) (9 / 8) :=
    hasSum_nine.congr_fun fun n => by rw [show (2 * (n : ℤ)).natAbs = 2 * n by omega, h4]
  have h3 : HasSum (fun n : ℕ => ((1 : ℝ) / 3) ^ (2 * (-((n : ℤ) + 1))).natAbs) (1 / 8) := by
    rw [show (1 : ℝ) / 8 = 1 / 9 * (9 / 8) by norm_num]
    exact (hasSum_nine.mul_left (1 / 9)).congr_fun fun n => by
      rw [show (2 * (-((n : ℤ) + 1))).natAbs = 2 * (n + 1) by omega, h4, pow_succ, mul_comm]
  rw [show (5 : ℝ) / 4 = 9 / 8 + 1 / 8 by norm_num]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => ((1 : ℝ) / 3) ^ (2 * n).natAbs) h2 h3

/-- **Lemma 10.** The sum of all block weights is one. -/
theorem hasSum_β (d : ℕ) : HasSum (fun k => (β d k : ℝ)) 1 := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' d
  · -- even degree: the odd integers
    have h2 := ((Equiv.addRight ((t : ℤ) - 1)).hasSum_iff (f := fun n : ℤ => ((1 : ℝ) / 3) ^ (2 * n + 1).natAbs)).2 hasSum_odd
    rw [show (1 : ℝ) = 3 / 4 / (3 / 4) by norm_num]
    refine (h2.div_const (3 / 4)).congr_fun fun k => ?_
    rw [Function.comp_apply, Equiv.coe_addRight]
    have h4 : (2 * k + ((d : ℤ) - 1)).natAbs = (2 * (k + ((t : ℤ) - 1)) + 1).natAbs := by omega
    have h5 : blockSum d = 3 / 4 := ite_eq_right (by omega)
    rw [β, h4, h5]; push_cast; rfl
  · -- odd degree: the even integers
    have h2 := ((Equiv.addRight (t : ℤ)).hasSum_iff (f := fun n : ℤ => ((1 : ℝ) / 3) ^ (2 * n).natAbs)).2 hasSum_even
    rw [show (1 : ℝ) = 5 / 4 / (5 / 4) by norm_num]
    refine (h2.div_const (5 / 4)).congr_fun fun k => ?_
    rw [Function.comp_apply, Equiv.coe_addRight]
    have h4 : (2 * k + ((d : ℤ) - 1)).natAbs = (2 * (k + (t : ℤ))).natAbs := by omega
    have h5 : blockSum d = 5 / 4 := ite_eq_left (by omega)
    rw [β, h4, h5]; push_cast; rfl

/-- **Lemma 10.** The numbers `χ r` have the sum `d`. -/
theorem hasSum_χ (d : ℕ) : HasSum (fun r => (χ d r : ℝ)) d := by
  have h1 : ∀ p : Fin d, HasSum (fun r : ℤ => (β d (r - (p : ℕ)) : ℝ)) 1 := fun p =>
    (Equiv.subRight ((p : ℕ) : ℤ)).hasSum_iff (f := fun k => (β d k : ℝ)) |>.2 (hasSum_β d)
  have h2 := hasSum_sum (s := univ) fun p _ => h1 p
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  convert h2 using 2 with r
  rw [χ]; push_cast; rfl

/-- Over all permutations the image of a fixed position takes every value equally often. -/
theorem sum_perm_apply {d : ℕ} (f : Fin d → ℚ) (a : Fin d) : (∑ p : Equiv.Perm (Fin d), f (p a)) = (d.factorial : ℚ) / d * ∑ j, f j := by
  have hd : (d : ℚ) ≠ 0 := by have := a.2; exact_mod_cast (by omega : d ≠ 0)
  have h1 : ∀ b, (∑ p : Equiv.Perm (Fin d), f (p b)) = ∑ p : Equiv.Perm (Fin d), f (p a) := fun b => by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b))]
    refine sum_congr rfl fun p _ => ?_
    simp [Equiv.Perm.mul_apply]
  have h2 : ∑ b : Fin d, ∑ p : Equiv.Perm (Fin d), f (p b) = d.factorial * ∑ j, f j := by
    rw [sum_comm, sum_congr rfl fun p _ => Equiv.sum_comp p f, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_congr rfl fun b _ => h1 b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  field_simp
  linarith

end Paper11
