import SubexponentialRanks.Positive

/-! # §1.1. Exponential witnesses with rational bases -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

variable {X : Type} {R : X → X → Prop} {A : Set X} {x : X} {w : X → ℕ}

theorem exponential (h : ¬ Pass R A w x) :
    ∃ i, 0 < i ∧ ∃ a : ℚ, 1 < a ∧ ∀ m, ∃ n : ℕ, m ≤ n ∧
      (a:ℝ)^n ≤ (prefixes R A w i n x).ncard := by
  obtain ⟨i,k,e,z⟩ := not_not.mp (mt success.mpr h)
  let d := 1/((k:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨a,l,t⟩ := exists_rat_btwn (Real.one_lt_rpow
    (show (1:ℝ) < 2 by norm_num) (half_pos hd))
  obtain ⟨j,hj⟩ := exists_nat_gt (2/d)
  refine ⟨i,e,a,by exact_mod_cast l,fun m => ?_⟩
  obtain ⟨n,v,b⟩ := z (max m j)
  have h1 : 2/d < (n:ℝ) :=
    hj.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans v))
  have pos : (0:ℝ) < n := (by positivity : 0 < 2/d).trans h1
  have r := (le_div_iff₀ pos).mp b
  have g := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity)).mp r
  have up : (a:ℝ)^n ≤ (2:ℝ)^(d/2 * n) := by
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact pow_le_pow_left₀ (by linarith) t.le n
  have p : 1 ≤ d/2 * (n:ℝ) := by linarith [(div_lt_iff₀ hd).mp h1]
  have big : 2 * (a:ℝ)^n ≤ (2:ℝ)^(d*n) := by
    apply (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 2)).trans
    conv => lhs; lhs; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨n,(le_max_left _ _).trans v,?_⟩
  have c : 2 * (a:ℝ)^n ≤ 1 + ((prefixes R A w i n x).ncard : ℝ) := big.trans g
  linarith [one_le_pow₀ l.le (n := n)]

end Removal
end SubexponentialRanks
