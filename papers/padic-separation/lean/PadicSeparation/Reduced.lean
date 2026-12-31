import PadicSeparation.Centers

/-! §4.2. A separate scale for each factor. Only the two extra
units of degree in (15) need to be paid for at the smaller scale. -/
noncomputable section
open Polynomial
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

theorem log_nat (n : ℕ) (h : 0 < n) : Real.logb p n ≤ (n:ℝ) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Real.logb,div_le_iff₀ (Real.log_pos pp),← Real.log_pow]
  have b : n ≤ p^n := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hp.out.two_le n)
  exact Real.log_le_log (by positivity) (by exact_mod_cast b)

theorem reduced_scale {a m : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    {n N K : ℕ} (nk : 2 ≤ K) (kn : K ≤ N) (nd : n ≤ N)
    (small : m ≤ bound a N) :
    ∃ T, K ≤ T ∧ n ≤ T ∧ T ≤ N ∧ m ≤ bound a T ∧
      Real.logb p T ≤ (K:ℝ) + n + 2 * Real.logb p m := by
  let q := ⌈m^2⌉₊
  let T := min N (max (max K n) q)
  have kt : K ≤ T := le_min kn ((le_max_left K n).trans (le_max_left _ _))
  have nt : n ≤ T := le_min nd ((le_max_right K n).trans (le_max_left _ _))
  have tp : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have k1 : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  refine ⟨T,kt,nt,min_le_left _ _,?_,?_⟩
  · by_cases h : T = N
    · rwa [h]
    have qT : q ≤ T := by unfold T at *; omega
    have le : m^2 ≤ (T:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr qT)
    exact le_trans (Real.le_sqrt_of_sq_le (le_trans le (by linarith)))
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_rpow tp ha))
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have mn := Real.logb_nonneg pp hm
  have le : (T:ℝ) ≤ max (max (K:ℝ) n) (2*m^2) := by
    have l : (T:ℝ) ≤ max (max (K:ℝ) n) (q:ℝ) := by exact_mod_cast min_le_right N (max (max K n) q)
    have u : (q:ℝ) < m^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    exact l.trans (max_le_max le_rfl (by nlinarith : (q:ℝ) ≤ 2*m^2))
  rcases le_max_iff.mp le with h|h
  · rcases le_max_iff.mp h with h|h
    · exact (Real.logb_le_logb_of_le pp (by linarith) h).trans
        ((log_nat (p := p) K (by omega)).trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · exact (Real.logb_le_logb_of_le pp (by linarith) h).trans
        ((log_nat (p := p) n (by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp [this] at h; linarith)).trans
        (by linarith))
  have t := Real.logb_le_logb_of_le pp (by linarith : 0 < (T:ℝ)) h
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Nat.cast_ofNat] at t
  have z := log_nat (p := p) 2 (by decide)
  norm_num at z
  have k2 : 2 ≤ (K:ℝ) := by exact_mod_cast nk
  linarith [Nat.cast_nonneg (α := ℝ) n]

end PadicSeparation
