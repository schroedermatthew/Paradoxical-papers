import Paper8.SolenoidDense
import Paper8.RankExampleAction

/-! Doubling is invertible. Its inverse drops the initial coordinate.
All additive coordinate maps commute with the resulting dilations. -/

open Paper8.Dyadic
noncomputable section
namespace Paper8.Solenoid

def twice : AddAut S where
  toFun x := x+x
  invFun x := ⟨fun n => x.val (n+1),fun n => x.property (n+1)⟩
  left_inv x := Subtype.ext (funext fun i => x.property i)
  right_inv x := Subtype.ext (funext fun i => x.property i)
  map_add' _ _ := add_add_add_comm _ _ _ _

def dil (k : Z) : AddAut S := k.toAdd • twice

@[simp] theorem dil_one (x : S) : dil 1 x = x := by
  change ((0:ℤ) • twice) x = x
  rw [zero_smul]
  rfl

theorem dil_mul (k l : Z) (x : S) : dil (k*l) x = dil k (dil l x) := by
  change ((k.toAdd+l.toAdd) • twice) x = _
  rw [add_zsmul]
  rfl

theorem dil_z (x : S) : dil z x = x+x := by
  change ((1:ℤ) • twice) x = _
  rw [one_smul]
  rfl

theorem integer_induction {P : Z → Prop} (base : P 1)
    (up : ∀ k, P k → P (z*k)) (down : ∀ k, P k → P (z⁻¹*k)) (k : Z) : P k := by
  have e : z ^ k.toAdd = k := by
    change k.toAdd • (1:ℤ) = k.toAdd
    simp
  exact e ▸ zpow_induction_left base up down k.toAdd

theorem dil_continuous (k : Z) : Continuous (dil k) := by
  induction k using integer_induction with
  | base => simpa only [show (⇑(dil 1)) = id from funext dil_one] using continuous_id (X := S)
  | up k ih =>
    have e : ⇑(dil (z*k)) = fun x => dil k x + dil k x :=
      funext fun x => by rw [dil_mul,dil_z]
    rw [e]
    exact ih.add ih
  | down k ih =>
    have e : ⇑(dil (z⁻¹*k)) = fun x => twice.symm (dil k x) := by
      funext x
      apply twice.injective
      rw [twice.apply_symm_apply,show twice = dil z by exact AddEquiv.ext (fun x => (dil_z x).symm),
        ← dil_mul,mul_inv_cancel_left]
    rw [e]
    apply Continuous.subtype_mk
    exact continuous_pi fun n => (coord_continuous (n+1)).comp ih

theorem dil_curve (k : Z) (r : ℝ) : dil k (curve r) = curve (2^k.toAdd * r) := by
  induction k using integer_induction with
  | base => simp
  | up k ih =>
    rw [dil_mul,dil_z,ih,← map_add]
    change _ = curve (2^((1:ℤ)+k.toAdd) * r)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_assoc,two_mul]
  | down k ih =>
    apply (dil z).injective
    rw [← dil_mul,mul_inv_cancel_left,ih,dil_z,← map_add,← two_mul,← mul_assoc]
    change _ = curve (2 * 2^(-(1:ℤ)+k.toAdd) * r)
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_neg_one,mul_inv_cancel_left₀ (by norm_num)]

theorem dil_faithful {k : Z} (h : ∀ x, dil k x = x) : k = 1 := by
  have e := h (curve 1)
  rw [dil_curve,mul_one] at e
  change k.toAdd = (0:ℤ)
  apply zpow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num)
  change (2:ℝ)^k.toAdd = 2^(0:ℤ)
  rw [zpow_zero]
  exact curve_injective e

end Paper8.Solenoid
