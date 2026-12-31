import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel

/-! §7.4. The integral unipotent Jordan block. The coordinate numbering
starts at zero, so a commutator shifts a basis vector one place forward. -/

noncomputable section
namespace Paper8.Jordan
variable {c : ℕ}

abbrev A (c : ℕ) := Fin c → ℤ
abbrev X (c : ℕ) := Multiplicative (A c)
abbrev Z := Multiplicative ℤ

def prev (x : A c) (i : Fin c) : ℤ :=
  if h : i.val = 0 then 0 else x ⟨i.val-1,by omega⟩

def back (x : A c) (i : Fin c) : ℤ :=
  x i - (if h : i.val = 0 then 0 else back x ⟨i.val-1,by omega⟩)
termination_by i.val

theorem back_spec (x : A c) (i : Fin c) : back x i = x i - prev (back x) i := by
  rw [back]
  rfl

theorem compare_prefix (x y : A c) (k : ℕ)
    (h : ∀ i : Fin c, i.val < k → x i + prev x i = y i + prev y i) :
    ∀ i : Fin c, i.val < k → x i = y i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have eq : prev x i = prev y i := by
      unfold prev
      split
      · rfl
      · exact ih (fun j hj => h j (by omega)) _ (by simp; omega)
    exact add_right_cancel ((h i hi).trans (by rw [eq]))

def block (c : ℕ) : AddAut (A c) where
  toFun x i := x i + prev x i
  invFun := back
  left_inv x := by
    funext i
    apply compare_prefix _ _ c _ i i.isLt
    intro j _
    rw [back_spec]
    exact sub_add_cancel _ _
  right_inv x := by
    funext i
    change back x i + prev (back x) i = x i
    rw [back_spec]
    exact sub_add_cancel _ _
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,prev]
    split <;> abel

def action (c : ℕ) : Z →* MulAut (X c) :=
  zpowersHom _ (AddEquiv.toMultiplicative (block c))

abbrev Target (c : ℕ) := SemidirectProduct (X c) Z (action c)

def z : Z := Multiplicative.ofAdd 1

theorem at_one (x : X c) (i : Fin c) :
    (action c z x).toAdd i = x.toAdd i + prev x.toAdd i := by
  change (((AddEquiv.toMultiplicative (block c) : MulAut (X c)) ^ (1:ℤ)) x).toAdd i = _
  rw [zpow_one]
  rfl

theorem stable_prefix (x : X c) (k : ℕ) (h : ∀ i : Fin c, i.val < k → x.toAdd i = 0)
    (a : Z) : ∀ i : Fin c, i.val ≤ k → (action c a x).toAdd i = x.toAdd i := by
  have fix (v : X c) (i : Fin c) (hi : i.val ≤ k)
      (hv : ∀ j : Fin c, j.val ≤ k → v.toAdd j = x.toAdd j) :
      (action c z v).toAdd i = x.toAdd i := by
    rw [at_one,hv i hi]
    unfold prev
    split
    · simp
    · rw [hv _ (by simp; omega),h ⟨i.val-1,by omega⟩ (by simp; omega),add_zero]
  let S := Subgroup.zpowers z
  have mem : a ∈ S := ⟨a.toAdd,by
    apply Multiplicative.toAdd.injective
    change a.toAdd • (1:ℤ) = a.toAdd
    simp⟩
  unfold S at mem
  rw [Subgroup.zpowers_eq_closure] at mem
  induction mem using Subgroup.closure_induction_left with
  | one => intro i hi; rw [map_one]; rfl
  | mul_left g hg a _ ih =>
    rw [Set.mem_singleton_iff.mp hg,map_mul]
    exact fun i hi => fix _ i hi ih
  | inv_mul_cancel g hg a _ ih =>
    rw [Set.mem_singleton_iff.mp hg]
    let v := action c (z⁻¹*a) x
    have hv : action c z v = action c a x := by
      unfold v
      rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel_left]
    intro i hi
    apply compare_prefix v.toAdd x.toAdd (k+1) _ i (by omega)
    intro j hj
    rw [← at_one,hv,ih j (by omega)]
    exact (fix x j (by omega) (fun _ _ => rfl)).symm.trans (at_one x j)

end Paper8.Jordan
