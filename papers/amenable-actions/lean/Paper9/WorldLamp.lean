import Paper9.CutFolner
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Countable.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-! §10. Repeated coordinates instead of a marker sequence. Only G
shifts, and the two natural-number coordinates are left unchanged.
The mask records the finite changes in source coordinates. -/
open Set
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase
abbrev Site (G : Type) := G × ℕ × ℕ
abbrev Space (G K : Type) := Site G → K

variable {G K : Type} [Group G] [Group K]

def go (g : G) (u : Site G) : Site G := (g*u.1,u.2)

@[simp] lemma go_one (u : Site G) : go 1 u = u := by simp [go]
@[simp] lemma go_go (g h : G) (u : Site G) : go g (go h u) = go (g*h) u := by simp [go,mul_assoc]

lemma go_inj (g : G) : Function.Injective (go g) :=
  Function.LeftInverse.injective (g := go g⁻¹) (by intro x; simp)

@[ext] structure Lamp (G K : Type) [Group G] [Group K] where
  move : G
  mask : Space G K
  support : {u | mask u ≠ 1}.Finite

namespace Lamp

instance : One (Lamp G K) := ⟨⟨1,1,by simp⟩⟩
instance : Mul (Lamp G K) where
  mul a b := ⟨a.move*b.move,fun u => a.mask (go b.move u) * b.mask u,by
    refine ((a.support.preimage (go_inj b.move).injOn).union b.support).subset ?_
    intro u hu
    by_contra bad
    have l : a.mask (go b.move u) = 1 := not_ne_iff.mp (fun h => bad (Or.inl h))
    have r : b.mask u = 1 := not_ne_iff.mp (fun h => bad (Or.inr h))
    exact hu (by rw [l,r,one_mul])⟩
instance : Inv (Lamp G K) where
  inv a := ⟨a.move⁻¹,fun u => (a.mask (go a.move⁻¹ u))⁻¹,by
    simpa using a.support.preimage (go_inj a.move⁻¹).injOn⟩

@[simp] theorem move_one : (1 : Lamp G K).move = 1 := rfl
@[simp] theorem move_mul (a b : Lamp G K) : (a*b).move = a.move*b.move := rfl
@[simp] theorem move_inv (a : Lamp G K) : (a⁻¹).move = a.move⁻¹ := rfl
@[simp] theorem unit (u : Site G) : (1 : Lamp G K).mask u = 1 := rfl
@[simp] theorem mult (a b : Lamp G K) (u) :
    (a*b).mask u = a.mask (go b.move u) * b.mask u := rfl
@[simp] theorem inverse (a : Lamp G K) (u) : (a⁻¹).mask u = (a.mask (go a.move⁻¹ u))⁻¹ := rfl

instance : Group (Lamp G K) where
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

instance : SMul (Lamp G K) (Space G K) where
  smul a x u := a.mask (go a.move⁻¹ u) * x (go a.move⁻¹ u)

lemma act (a : Lamp G K) (x : Space G K) (u) :
    (a • x) u = a.mask (go a.move⁻¹ u) * x (go a.move⁻¹ u) := rfl

instance : MulAction (Lamp G K) (Space G K) where
  one_smul x := by funext u; simp [act]
  mul_smul a b x := by funext u; simp [act,mul_assoc]

lemma at_source (a : Lamp G K) (x : Space G K) (u) :
    (a • x) (go a.move u) = a.mask u * x u := by simp [act]

instance [TopologicalSpace K] [IsTopologicalGroup K] :
    ContinuousConstSMul (Lamp G K) (Space G K) :=
  ⟨fun _ => continuous_pi fun _ => continuous_const.mul (continuous_apply _)⟩

def shift (g : G) : Lamp G K := ⟨g,1,by simp⟩

end Lamp
end Paper9.UniversalCase
