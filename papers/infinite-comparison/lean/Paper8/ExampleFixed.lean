import Paper8.ExampleFixedCore
import Mathlib.Data.Set.Card

/-! §10.1. Exactly two ends are fixed by each nonidentity group
element. Cyclic reduction conjugates the arbitrary case to the two
opposite cylinders treated in ExampleFixedCore. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

theorem TwoFixed.conjugate {g : Q} (h : TwoFixed g) (a : Q) :
    TwoFixed (a * g * a⁻¹) := by
  obtain ⟨x,y,ne,eq⟩ := h
  refine ⟨a • x,a • y,fun e => ne (MulAction.injective a e),fun z => ?_⟩
  rw [mul_smul,mul_smul,smul_eq_iff_eq_inv_smul,eq,inv_smul_eq_iff,inv_smul_eq_iff]

private theorem cyclic_decomposition (g : Q) (hne : g ≠ 1) :
    ∃ (a : Q) (w : List Letter), FreeGroup.IsCyclicallyReduced w ∧ w ≠ [] ∧
      g = a * evalWord w * a⁻¹ := by
  let u := (freeEquiv.symm g).toWord
  let w := FreeGroup.reduceCyclically u
  let a := FreeGroup.reduceCyclically.conjugator u
  have e : evalWord a * evalWord w * (evalWord a)⁻¹ = g := by
    unfold evalWord
    rw [← map_inv,← map_mul,← map_mul,FreeGroup.inv_mk,FreeGroup.mul_mk,
      FreeGroup.mul_mk,FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically]
    exact (congrArg freeEquiv FreeGroup.mk_toWord).trans (freeEquiv.apply_symm_apply g)
  refine ⟨evalWord a,w,
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord,?_,e.symm⟩
  intro he
  apply hne
  rw [← e,he,show evalWord [] = 1 from map_one freeEquiv,mul_one,mul_inv_cancel]

/-- The two distinct fixed ends, with exhaustion of the fixed set. -/
theorem two_fixed (g : Q) (hne : g ≠ 1) :
    ∃ x y : Space, x ≠ y ∧ ∀ z : Space, g • z = z ↔ z = x ∨ z = y := by
  obtain ⟨a,w,hc,hw,he⟩ := cyclic_decomposition g hne
  rw [he]
  exact (two_of_cyclic hc hw).conjugate a

theorem fixed_ncard (g : Q) (hne : g ≠ 1) :
    {x : Space | g • x = x}.ncard = 2 := by
  obtain ⟨x,y,ne,h⟩ := two_fixed g hne
  exact Set.ncard_eq_two.mpr ⟨x,y,ne,Set.ext h⟩

end Paper8.Ends
