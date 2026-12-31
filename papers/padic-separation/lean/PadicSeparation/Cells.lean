import PadicSeparation.Profiles
import PadicSeparation.Grid
import PadicSeparation.Evaluations

/-! §2. An injective code for complex evaluations with separated products. -/
noncomputable section
open Finset
namespace PadicSeparation

variable {h u j : ℕ} {B : ℝ}

abbrev Code (h u j : ℕ) := Records h u × (Fin h → Fin j × Fin j)

theorem encode_row (f : Fin h → ℂ) (hu : 0 < u) (hj : 0 < j)
    (lo : 1 ≤ (∏ i, ‖f i‖)^2) (hi : ∀ i, Real.logb 2 ‖f i‖ ≤ u) :
    ∃ w : Code h u j, (readRecord w.1 = fun i => exponent ‖f i‖) ∧
      ∀ i, ∃ a b, w.2 i = square (R := radius (readRecord w.1 i)) a hj (f i) b := by
  have pn : 0 ≤ ∏ i, ‖f i‖ := prod_nonneg fun _ _ => norm_nonneg _
  have pp : 1 ≤ ∏ i, ‖f i‖ := by nlinarith
  have nn : ∏ i, ‖f i‖ ≠ 0 := (zero_lt_one.trans_le pp).ne'
  have pos (i) := lt_of_le_of_ne (norm_nonneg (f i))
    ((Finset.prod_ne_zero_iff.mp nn) i (mem_univ _)).symm
  have max (i) : exponent ‖f i‖ ≤ (u:ℤ) :=
    Int.ceil_le.mpr (by rw [Int.cast_natCast]; exact hi i)
  have low : 0 ≤ ∑ i, exponent ‖f i‖ := by
    have t := Real.logb_nonneg (by norm_num : (1:ℝ)<2) pp
    rw [Real.logb_prod _ _ (fun i _ => (pos i).ne')] at t
    have ge : (0:ℝ) ≤ ∑ i, ((exponent ‖f i‖):ℝ) :=
      t.trans (sum_le_sum fun i _ => Int.le_ceil _)
    exact_mod_cast ge
  obtain ⟨w,e⟩ := encode_sizes hu _ max low
  have b (i) : ‖f i‖ ≤ radius (readRecord w i) := by
    rw [e]
    exact (exponent_bound (pos i)).1
  let q i := square ((pos i).trans_le (b i)) hj (f i) (b i)
  exact ⟨⟨w,q⟩,e,fun i => ⟨(pos i).trans_le (b i),b i,rfl⟩⟩

theorem separate {f g : Fin h → ℂ} (hh : 0 < h) (hb : 0 < B) (hj : 64*B ≤ j)
    (mass : (∏ i, ‖f i‖)^2 ≤ (3*B)^(2*h))
    (close : ∀ i, ‖f i-g i‖ * j ≤ 12*‖f i‖) :
    (∏ i, ‖f i-g i‖)^2 < 1 := by
  have c := prod_le_prod₀ (s := univ) (fun i _ => by positivity) (fun i _ => close i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at c
  have l : (36*B)^(2*h) < (j:ℝ)^(2*h) :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  have t : ((∏ i, ‖f i-g i‖) * j^h)^2 < ((j:ℝ)^h)^2 := by
    calc
      _ ≤ ((12:ℝ)^h * ∏ i, ‖f i‖)^2 := pow_le_pow_left₀ (by positivity) c _
      _ ≤ ((12:ℝ)^h)^2 * (3*B)^(2*h) := by rw [mul_pow]; gcongr
      _ = (36*B)^(2*h) := by rw [← pow_mul,Nat.mul_comm h,← mul_pow]; ring_nf
      _ < _ := by rw [← pow_mul,Nat.mul_comm h]; exact l
  rw [mul_pow] at t
  exact lt_of_mul_lt_mul_right (t.trans_eq (one_mul _).symm) (sq_nonneg _)

end PadicSeparation
