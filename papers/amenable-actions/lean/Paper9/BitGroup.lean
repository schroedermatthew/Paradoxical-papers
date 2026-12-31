import Paper9.BitSpaceDefs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.LocallyConstant.Basic

/-! §9.6. The translating group with finitely many active lamp coordinates.
Lamps are recorded at the target of the base move. -/

open Set
noncomputable section
namespace Paper9.Bits

variable {H I Y : Type} [Group H] [TopologicalSpace Y] [MulAction H Y] [MulAction H I]
  {U : I → Set Y}
  (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)

@[ext] structure K (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i) where
  move : H
  lamp : Y → I → ZMod 2
  lc : IsLocallyConstant lamp
  fin : {i | ∃ y, lamp y i ≠ 0}.Finite
  sub : ∀ y i, lamp y i ≠ 0 → y ∈ U i

namespace K

variable {hU} [ContinuousConstSMul H Y]

instance : One (K hU) := ⟨⟨1,fun _ _ => 0,IsLocallyConstant.const _,by simp,by simp⟩⟩
instance : Mul (K hU) where
  mul a b := ⟨a.move*b.move,fun y i => a.lamp y i + b.lamp (a.move⁻¹ • y) (a.move⁻¹ • i),
    a.lc.comp₂ (b.lc.comp_continuous (continuous_const_smul a.move⁻¹))
      (fun c d i => c i + d (a.move⁻¹ • i)),by
    refine (a.fin.union (b.fin.preimage (MulAction.injective a.move⁻¹).injOn)).subset ?_
    rintro i ⟨y,ne⟩
    by_cases h : a.lamp y i = 0
    · exact .inr ⟨_,by simpa [h] using ne⟩
    exact .inl ⟨y,h⟩,by
    intro y i ne
    by_cases h : a.lamp y i = 0
    · exact (hU a.move⁻¹ i y).mp (b.sub _ _ (by simpa [h] using ne))
    exact a.sub _ _ h⟩

instance : Inv (K hU) where
  inv a := ⟨a.move⁻¹,fun y i => -a.lamp (a.move • y) (a.move • i),
    (a.lc.comp_continuous (continuous_const_smul a.move)).comp
      (fun c i => -c (a.move • i)),by
    refine (a.fin.preimage (MulAction.injective a.move).injOn).subset ?_
    rintro i ⟨y,ne⟩
    exact ⟨_,neg_ne_zero.mp ne⟩,fun y i ne => (hU a.move i y).mp
      (a.sub _ _ (neg_ne_zero.mp ne))⟩

omit [ContinuousConstSMul H Y] in
@[simp] lemma move_one : (1 : K hU).move = 1 := rfl
@[simp] lemma move_mul (a b : K hU) : (a*b).move = a.move*b.move := rfl
@[simp] lemma move_inv (a : K hU) : (a⁻¹).move = a.move⁻¹ := rfl
omit [ContinuousConstSMul H Y] in
@[simp] lemma lamp_one (y : Y) (i : I) : (1 : K hU).lamp y i = 0 := rfl
@[simp] lemma lamp_mul (a b : K hU) (y : Y) (i : I) :
    (a*b).lamp y i = a.lamp y i + b.lamp (a.move⁻¹ • y) (a.move⁻¹ • i) := rfl
@[simp] lemma lamp_inv (a : K hU) (y : Y) (i : I) :
    (a⁻¹).lamp y i = -a.lamp (a.move • y) (a.move • i) := rfl

instance : Group (K hU) where
  mul_assoc a b c := by ext <;> simp [mul_assoc,add_assoc,mul_smul]
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp

end K
end Paper9.Bits
