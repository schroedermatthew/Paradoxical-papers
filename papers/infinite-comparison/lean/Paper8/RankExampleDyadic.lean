import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring

/-! §10.3. The additive dyadic rationals and their doubling automorphism. -/

noncomputable section
namespace Paper8.Dyadic

def D : AddSubgroup ℚ where
  carrier := {x | ∃ n : ℕ, ∃ z : ℤ, (2:ℚ)^n * x = z}
  zero_mem' := ⟨0,0,by simp⟩
  neg_mem' := by
    rintro x ⟨n,z,h⟩
    exact ⟨n,-z,by rw [mul_neg,h,Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨n,z,h⟩ ⟨m,w,e⟩
    refine ⟨n+m,2^m*z + 2^n*w,?_⟩
    push_cast
    rw [← h,← e,pow_add]
    ring

def u : D := ⟨1,0,1,by simp⟩

theorem u_ne : u ≠ 0 := fun e => one_ne_zero (show (1:ℚ) = 0 from congrArg Subtype.val e)

theorem clear (x : D) : ∃ n : ℕ, ∃ z : ℤ, (2^n : ℕ) • x = z • u := by
  obtain ⟨n,z,h⟩ := x.property
  refine ⟨n,z,Subtype.ext ?_⟩
  change (2^n : ℕ) • x.val = z • (1:ℚ)
  rw [nsmul_eq_mul,zsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  exact h

def double : AddAut D where
  toFun x := x + x
  invFun x := ⟨x.val / 2,by
    obtain ⟨n,z,h⟩ := x.property
    exact ⟨n+1,z,by rw [pow_succ,← h]; ring⟩⟩
  left_inv x := Subtype.ext (show (x.val+x.val)/2 = x.val by ring)
  right_inv x := Subtype.ext (show x.val/2 + x.val/2 = x.val by ring)
  map_add' x y := by rw [add_add_add_comm]

theorem clear_pair (x y : D) : ∃ n : ℕ, ∃ z w : ℤ, (2^n : ℕ) • x = z • u ∧
    (2^n : ℕ) • y = w • u := by
  obtain ⟨n,z,h⟩ := clear x
  obtain ⟨m,w,e⟩ := clear y
  refine ⟨n+m,2^m*z,2^n*w,?_,?_⟩
  · rw [add_comm,pow_add,mul_smul,h,mul_smul,← natCast_zsmul]
    simp
  · rw [pow_add,mul_smul,e,mul_smul,← natCast_zsmul]
    simp

end Paper8.Dyadic
