import Paper8.RankExampleDyadic
import Paper8.WreathDefs
import Paper8.ExampleMatrices
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Positivity

/-! §10.3. The line and plane dyadic semidirect products. -/

open Paper8.Plane
noncomputable section
namespace Paper8.Dyadic

abbrev Z := Multiplicative ℤ
abbrev Line := Multiplicative D
abbrev PlaneD := Multiplicative (D × D)
def scale : Z →* MulAut Line := zpowersHom _ (AddEquiv.toMultiplicative double)
def scale₂ : Z →* MulAut PlaneD :=
  zpowersHom _ (AddEquiv.toMultiplicative (double.prodCongr double))
abbrev BS := SemidirectProduct Line Z scale
abbrev N := SemidirectProduct PlaneD Z scale₂
abbrev First := Wreath BS Q Q

def z : Z := Multiplicative.ofAdd 1

theorem scale_z (x : Line) : scale z x = x^2 := by
  change ((AddEquiv.toMultiplicative double : MulAut Line) ^ (1:ℤ)) x = _
  rw [zpow_one,pow_two]
  rfl

theorem scale₂_z (x : PlaneD) : scale₂ z x = x^2 := by
  let f : MulAut PlaneD := AddEquiv.toMultiplicative (double.prodCongr double)
  change (f ^ (1:ℤ)) x = _
  rw [zpow_one,pow_two]
  rfl

theorem no_torsion (x : D) (k : ℕ) (h : 0 < k) (he : k • x = 0) : x = 0 := by
  apply Subtype.ext
  have eq : (k:ℚ) * x.val = 0 := by
    rw [← nsmul_eq_mul]
    exact congrArg Subtype.val he
  exact (mul_eq_zero.mp eq).resolve_left (by positivity)

theorem cancel (n : ℕ) (h : 0 < n) {x y : D × D} (e : n • x = n • y) : x = y := by
  apply sub_eq_zero.mp
  have he : n • (x-y) = 0 := by rw [smul_sub,e,sub_self]
  exact Prod.ext (no_torsion _ n h (congrArg Prod.fst he))
    (no_torsion _ n h (congrArg Prod.snd he))

end Paper8.Dyadic
