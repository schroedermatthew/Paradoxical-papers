import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §10.1. The equally spaced grid on the unit circle is a closed
1/(2k)-net. Rounding on the real line handles the wrap at zero. -/

namespace Paper8.Rotate
private abbrev T := AddCircle (1 : ℝ)

theorem grid {k : ℕ} (hk : 0 < k) (x : AddCircle (1 : ℝ)) :
    ∃ i : Fin k, dist x ((((i.val : ℝ) / k) : ℝ) : AddCircle (1 : ℝ)) ≤ 1 / 2 / k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  let n := round (y * k)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  let i : Fin k := ⟨(n % k).toNat,by have := Int.emod_lt_of_pos n hk'; omega⟩
  have hi : (i.val : ℤ) = n % k :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')
  have eq : (n : ℝ) = (i.val : ℝ) + k * ((n / k : ℤ) : ℝ) := by
    exact_mod_cast (show n = (i.val : ℤ) + k * (n / k) by rw [hi,Int.emod_add_mul_ediv])
  have mod_eq : (((n : ℝ) / k : ℝ) : T) = (((i.val : ℝ) / k : ℝ) : T) := by
    rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    refine ⟨n / k,?_⟩
    rw [zsmul_eq_mul,mul_one]
    field_simp
    linarith
  refine ⟨i,?_⟩
  change dist (y : T) (((i.val : ℝ) / k : ℝ) : T) ≤ _
  rw [← mod_eq,dist_eq_norm,← AddCircle.coe_sub]
  refine le_trans (show ‖((y - (n : ℝ) / k : ℝ) : T)‖ ≤ ‖y - (n : ℝ) / k‖ from
    QuotientAddGroup.norm_mk_le_norm) ?_
  rw [Real.norm_eq_abs,show y - n / (k : ℝ) = (y * k - n) / k by field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le

end Paper8.Rotate
