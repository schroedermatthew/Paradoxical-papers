import PadicSeparation.Basic

/-! # §1. The sharp finite lower bound from the residue pigeonhole argument -/
noncomputable section
open Filter
namespace PadicSeparation
variable {p N B k : ℕ} [hp : Fact p.Prime]

theorem pigeonhole (x : ℤ_[p]) (h : p^k < (B+1)^(N+1)) :
    (k : ℕ∞) ≤ maxVal N B x := by
  let f (b : Fin (N+1) → Fin (B+1)) : Coeff N := fun i => (b i).val
  let r := fun b => PadicInt.toZModPow k (value x (f b))
  obtain ⟨b,c,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]; exact h)
  have hn : f b - f c ≠ 0 := by
    intro e
    apply ne
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun (sub_eq_zero.mp e) i))
  have hb : bounded B (f b - f c) := by
    intro i
    change -(B : ℤ) ≤ ((b i).val : ℤ) - (c i).val ∧ ((b i).val : ℤ) - (c i).val ≤ B
    omega
  refine le_trans ?_ (le_maxVal hn hb x)
  rw [digits,value_sub,map_sub,sub_eq_zero]
  exact eq

omit hp in
theorem count_iff (h : 1 < p) :
    p^k < (B+1)^(N+1) ↔ (k : ℝ) < (N+1 : ℝ) * Real.logb p (B+1) := by
  have b : 1 < (p : ℝ) := by exact_mod_cast h
  have e := Real.lt_logb_iff_rpow_lt (x := (k : ℝ)) b
    (show 0 < ((B : ℝ)+1)^(N+1) by positivity)
  rw [Real.logb_pow,Real.rpow_natCast,Nat.cast_add,Nat.cast_one] at e
  rw [e]
  exact_mod_cast Iff.rfl

omit hp in
theorem threshold_exact (h : 1 < p) (hb : 1 ≤ B) :
    p^k < (B+1)^(N+1) ↔ k ≤ ⌈(N+1 : ℝ)*Real.logb p (B+1)⌉₊ - 1 := by
  have base : 1 < (p : ℝ) := by exact_mod_cast h
  have big : 1 < (B : ℝ)+1 := by exact_mod_cast (show 1 < B+1 by omega)
  have pos := Nat.ceil_pos.mpr (mul_pos (show 0 < (N : ℝ)+1 by positivity)
    (Real.logb_pos base big))
  rw [count_iff h,← Nat.lt_ceil]
  omega

theorem height_pos {a : ℝ} (ha : 0 ≤ a) (hn : 2 ≤ N) : 1 ≤ ⌊(N : ℝ)^a⌋₊ :=
  Nat.le_floor (by simpa using Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)) ha)

/-- Theorem 1, (1), including the subtraction of one at integer logarithms. -/
theorem theorem1_lower (x : ℤ_[p]) {a : ℝ} (ha : 0 ≤ a) (hn : 2 ≤ N) :
    ((⌈(N+1 : ℝ)*Real.logb p (⌊(N : ℝ)^a⌋₊ + 1)⌉₊ - 1 : ℕ) : ℕ∞) ≤ V a N x :=
  pigeonhole x ((threshold_exact hp.out.one_lt (height_pos ha hn)).mpr le_rfl)

/-- The floor estimate stated after (1) is valid for every parameter. -/
theorem lower_floor (x : ℤ_[p]) {a : ℝ} (ha : 0 ≤ a) (hn : 2 ≤ N) :
    (⌊a * (N+1 : ℝ) * Real.logb p N⌋₊ : ℕ∞) ≤ V a N x := by
  have b : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have g : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have big := Real.logb_lt_logb b (show 0 < (N : ℝ)^a by positivity)
    (Nat.lt_floor_add_one ((N : ℝ)^a))
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at big
  refine pigeonhole x ((count_iff hp.out.one_lt).mpr ?_)
  have l := Real.logb_pos b g
  apply lt_of_le_of_lt (Nat.floor_le (by positivity))
  rw [mul_comm a, mul_assoc]
  exact mul_lt_mul_of_pos_left big (by positivity)

/-- Lower-limit form of (2). Eventually the normalized value is at least a.
The quantifier over finite values also covers an infinite maximum. -/
theorem lower_eventually (x : ℤ_[p]) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, V a n x = k →
      a ≤ (k : ℝ) / (n * Real.logb p n) := by
  have b : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  by_cases h : a = 0
  · filter_upwards [eventually_ge_atTop 2] with n hn k _
    have l := Real.logb_pos b (show 1 < (n : ℝ) by exact_mod_cast (show 1 < n by omega))
    rw [h]
    positivity
  have pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  obtain ⟨m,hm⟩ := exists_nat_gt ((p : ℝ) ^ a⁻¹)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop m] with n hn le k e
  have l : a⁻¹ < Real.logb p n := (Real.lt_logb_iff_rpow_lt b (by positivity)).mpr
    (hm.trans_le (Nat.cast_le.mpr le))
  have t := (inv_lt_iff_one_lt_mul₀ pos).mp l
  have u := lower_floor x ha hn
  rw [e,ENat.natCast_le_natCast] at u
  have r := (Nat.lt_floor_add_one (a * (n+1 : ℝ) * Real.logb p n)).trans_le
    (add_le_add_left (Nat.cast_le.mpr u) 1)
  have lp := Real.logb_pos b (show 1 < (n : ℝ) by exact_mod_cast (show 1 < n by omega))
  rw [le_div_iff₀ (by positivity)]
  linarith
end PadicSeparation
