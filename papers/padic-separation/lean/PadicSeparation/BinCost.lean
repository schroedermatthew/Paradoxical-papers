import PadicSeparation.Centers

/-! # §2. The cost of the dyadic size records and the squares -/
noncomputable section
namespace PadicSeparation

def U (a : ℝ) (N n : ℕ) := ⌈Real.logb 2 ((3:ℝ)^n * bound a N)⌉₊ + 1
def J (a : ℝ) (N : ℕ) := ⌈64 * bound a N⌉₊

theorem one_bound {a : ℝ} (ha : 0 ≤ a) {N : ℕ} (hn : 1 ≤ N) : 1 ≤ bound a N := by
  have e : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith))
    (Real.one_le_rpow e ha)

namespace Bins

variable {a : ℝ} {N n : ℕ}

def factor (a : ℝ) := (3+a)/Real.log 2 + 2

theorem factor_nonneg (ha : 0 ≤ a) : 0 ≤ factor a := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold factor
  positivity

theorem height (ha : 0 ≤ a) (lo : 1 ≤ N) (hi : n ≤ N) :
    Real.log ((3:ℝ)^n * bound a N) ≤ (3+a)*N := by
  have le : (n:ℝ) ≤ N := by exact_mod_cast hi
  have p : 0 < (N:ℝ) := by exact_mod_cast lo
  rw [bound,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_rpow p]
  have a1 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  have a2 := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)+1 by positivity)
  have a3 : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos p]
  linarith [mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left a3 ha]

/-- The number U in the size count grows at most linearly in N. -/
theorem sizes (ha : 0 ≤ a) (lo : 1 ≤ N) (hi : n ≤ N) : (U a N n:ℝ) ≤ factor a * N := by
  have p : 1 ≤ (N:ℝ) := by exact_mod_cast lo
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have a1 : 1 ≤ (3:ℝ)^n * bound a N :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_bound ha lo)
  have a2 := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) a1)
  have a3 := div_le_div_of_nonneg_right (height ha lo hi) h.le
  rw [U,Nat.cast_add,Nat.cast_one,factor,add_mul,div_mul_eq_mul_div]
  unfold Real.logb at *
  linarith

theorem squares (ha : 0 ≤ a) (lo : 1 ≤ N) : (J a N:ℝ) ≤ 65 * bound a N := by
  have b := one_bound ha lo
  have c := Nat.ceil_lt_add_one (show 0 ≤ 64 * bound a N by linarith)
  unfold J
  linarith

/-- Combine one size coordinate with one square. The two copies of
the square root in the Mahler bound supply the second power of N. -/
theorem unit_cost (ha : 0 ≤ a) (lo : 1 ≤ N) (hi : n ≤ N) :
    (4 * (U a N n:ℝ)) * (J a N * (J a N:ℝ)) ≤
      (Real.sqrt (33800 * factor a) * (N:ℝ)^(a+1))^2 := by
  have p : 0 < (N:ℝ) := by exact_mod_cast lo
  have f := factor_nonneg ha
  have b : 0 ≤ bound a N := zero_le_one.trans (one_bound ha lo)
  have w := squares ha lo
  have g : (N:ℝ)+1 ≤ 2*N := by linarith [show 1 ≤ (N:ℝ) by exact_mod_cast lo]
  calc
    _ ≤ 4 * (factor a * N) * (65 * bound a N)^2 := by
      rw [sq]
      gcongr
      exact sizes ha lo hi
    _ = 4 * (factor a * N) * (65^2 * (((N:ℝ)+1) * ((N:ℝ)^a)^2)) := by
      rw [bound,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    _ ≤ 4 * (factor a * N) * (65^2 * ((2*(N:ℝ)) * ((N:ℝ)^a)^2)) := by gcongr
    _ = _ := by
      rw [Real.rpow_add_one p.ne',mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
      ring

end Bins

/-- The total number of records in §2 is at most the right hand side of (5). -/
theorem bin_cost {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, 1 ≤ n → n ≤ N →
      ((↑((4 * U a N n)^(n/2+1) * (J a N * J a N)^(n/2+1)) : ℝ)) ≤
        (C * (N:ℝ)^(a+1))^evenAbove n := by
  refine ⟨Real.sqrt (33800 * Bins.factor a),Real.sqrt_nonneg _,?_⟩
  intro N n lo hi
  rw [← mul_pow,evenAbove,pow_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (Bins.unit_cost ha (lo.trans hi) hi) _

end PadicSeparation
