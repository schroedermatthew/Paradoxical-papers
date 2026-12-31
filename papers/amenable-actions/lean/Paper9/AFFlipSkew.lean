import Paper9.ShiftDefs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.ZMod

/-! End of §4. Finite changes in the first binary sequence,
followed by a continuous choice of finite changes in the second. -/

open Set Topology Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.AFFlip

abbrev K := Multiplicative (ZMod 2)
abbrev A := ℕ → K
abbrev X := A × A

def Thin (a : A) := {i | a i ≠ 1}.Finite

theorem thin_one : Thin 1 := by simp [Thin]

theorem Thin.inv {a : A} (h : Thin a) : Thin a⁻¹ := by simpa [Thin] using h

theorem Thin.mul {a b : A} (h : Thin a) (k : Thin b) : Thin (a*b) := by
  apply (Set.Finite.union h k).subset
  intro i hi
  by_contra e
  have p : a i = 1 := not_ne_iff.mp (fun n => e (.inl n))
  have q : b i = 1 := not_ne_iff.mp (fun n => e (.inr n))
  exact hi (by rw [Pi.mul_apply,p,q,one_mul])

@[ext] structure Skew where
  shift : A
  mask : A → A
  support : Thin shift
  thin : ∀ a, Thin (mask a)
  cont : Continuous mask

namespace Skew

instance : One Skew := ⟨⟨1,fun _ => 1,thin_one,fun _ => thin_one,continuous_const⟩⟩

instance : Mul Skew where
  mul g h := ⟨g.shift*h.shift,fun a => g.mask (h.shift*a)*h.mask a,
    g.support.mul h.support,fun _ => (g.thin _).mul (h.thin _),
    (g.cont.comp (continuous_const.mul continuous_id)).mul h.cont⟩

instance : Inv Skew where
  inv g := ⟨g.shift⁻¹,fun a => (g.mask (g.shift⁻¹*a))⁻¹,
    g.support.inv,fun _ => (g.thin _).inv,
    (g.cont.comp (continuous_const.mul continuous_id)).inv⟩

@[simp] theorem shift_one : (1 : Skew).shift = 1 := rfl
@[simp] theorem mask_one (a : A) : (1 : Skew).mask a = 1 := rfl
@[simp] theorem shift_mul (g h : Skew) : (g*h).shift = g.shift*h.shift := rfl
@[simp] theorem mask_mul (g h : Skew) (a : A) :
    (g*h).mask a = g.mask (h.shift*a)*h.mask a := rfl
@[simp] theorem shift_inv (g : Skew) : (g⁻¹).shift = g.shift⁻¹ := rfl
@[simp] theorem mask_inv (g : Skew) (a : A) :
    (g⁻¹).mask a = (g.mask (g.shift⁻¹*a))⁻¹ := rfl

instance : Group Skew where
  mul_assoc g h l := by
    apply Skew.ext
    · simp [mul_assoc]
    · funext a; simp [mul_assoc]
  one_mul g := Skew.ext (one_mul _) (funext fun _ => by simp)
  mul_one g := Skew.ext (mul_one _) (funext fun _ => by simp)
  inv_mul_cancel g := Skew.ext (inv_mul_cancel _) (funext fun _ => by simp)

instance : SMul Skew X where
  smul g x := (g.shift*x.1,g.mask x.1*x.2)

theorem act (g : Skew) (x : X) : g • x = (g.shift*x.1,g.mask x.1*x.2) := rfl

instance : MulAction Skew X where
  one_smul x := by simp [act]
  mul_smul g h x := by simp [act,mul_assoc]

instance : ContinuousConstSMul Skew X where
  continuous_const_smul g := (continuous_const.mul continuous_fst).prodMk
    ((g.cont.comp continuous_fst).mul continuous_snd)

def proj : Skew →* A := ⟨⟨shift,rfl⟩,fun _ _ => rfl⟩

end Skew

end Paper9.AFFlip
