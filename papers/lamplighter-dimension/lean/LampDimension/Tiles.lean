import LampDimension.Families

/-! # §5.1. Integer strips and gaps between surviving intervals -/
open scoped Classical
noncomputable section
namespace LampDimension.Strip

variable {s k x y i : ℤ}

theorem interval (pos : 0 < s) (x : ℤ) :
    x/s*s ≤ x ∧ x < (x/s+1)*s := by
  have a := Int.emod_nonneg x pos.ne'
  have b := Int.emod_lt_of_pos x pos
  have c := Int.emod_add_mul_ediv x s
  rw [add_mul,mul_comm (x/s)]
  omega

theorem next (pos : 0 < s) (move : y ≤ x+s) : y/s ≤ x/s+1 := by
  by_contra! h
  have a := mul_le_mul_of_nonneg_right (show x/s+1+1 ≤ y/s by omega) pos.le
  rw [add_mul] at a
  have b := interval pos x
  have c := interval pos y
  omega

theorem same (pos : 0 < s) (move : |y-x| ≤ s) (parity : x/s%2 = y/s%2) :
    x/s = y/s := by
  have d := abs_le.mp move
  have a := next pos (show y ≤ x+s by omega)
  have b := next pos (show x ≤ y+s by omega)
  omega

theorem interior (pos : 0 < k) (ip : 0 ≤ i) (ik : i < k) (good : x%k ≠ i) :
    (x-i)/k*k < x-i := by
  have a := interval pos (x-i)
  refine lt_of_le_of_ne a.1 fun e => good ?_
  have h : x = i + (x-i)/k*k := by omega
  calc
    x%k = (i + (x-i)/k*k)%k := congrArg (·%k) h
    _ = i := by rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt ip ik]

theorem side (pos : 0 < k) (ip : 0 ≤ i) (ik : i < k) (good : y%k ≠ i)
    (near : y ≤ x+1) : (y-i)/k ≤ (x-i)/k := by
  by_contra! h
  have a := mul_le_mul_of_nonneg_right (show (x-i)/k+1 ≤ (y-i)/k by omega) pos.le
  have b := interval pos (x-i)
  have c := interior pos ip ik good
  omega

def piece (s k i x : ℤ) := (x/s-i)/k

theorem connected (sp : 0 < s) (pos : 0 < k) (ip : 0 ≤ i) (ik : i < k)
    (hx : x/s%k ≠ i) (hy : y/s%k ≠ i) (move : |y-x| ≤ s) :
    piece s k i x = piece s k i y := by
  have d := abs_le.mp move
  exact le_antisymm (side pos ip ik hx (next sp (by omega)))
    (side pos ip ik hy (next sp (by omega)))

theorem width (sp : 0 < s) (pos : 0 < k) (eq : piece s k i x = piece s k i y) :
    |y-x| ≤ k*s := by
  unfold piece at eq
  have a := interval pos (x/s-i)
  have b := interval pos (y/s-i)
  rw [eq,add_mul] at a
  rw [add_mul] at b
  have u := mul_le_mul_of_nonneg_right (show y/s+1 ≤ x/s+k by omega) sp.le
  have v := mul_le_mul_of_nonneg_right (show x/s+1 ≤ y/s+k by omega) sp.le
  rw [add_mul (x/s) k] at u
  rw [add_mul (y/s) k] at v
  rw [abs_le]
  have l := interval sp x
  have r := interval sp y
  omega

end LampDimension.Strip
