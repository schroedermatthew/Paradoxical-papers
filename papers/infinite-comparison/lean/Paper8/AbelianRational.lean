import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.OrderOfElement

/-! §6.4. Rational coordinates on an abelian group of finite torsion-free
rank. Rationalization has exactly the torsion subgroup as kernel. -/

open TensorProduct
noncomputable section
namespace Paper8.Abelian
variable {A ι : Type} [AddCommGroup A]

theorem rational_kernel (x : A) :
    (1 : ℚ) ⊗ₜ[ℤ] x = 0 ↔ IsOfFinAddOrder x := by
  change (TensorProduct.mk ℤ ℚ A 1) x = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ),isOfFinAddOrder_iff_zsmul_eq_zero]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s.val,nonZeroDivisors.coe_ne_zero s,hs⟩
  · rintro ⟨s,hn,hs⟩
    exact ⟨⟨s,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,hs⟩

/-- Automorphisms give fixed rational linear maps in the chosen coordinates. -/
theorem rational_coordinates [FiniteDimensional ℚ (ℚ ⊗[ℤ] A)] (α : ι → AddAut A) :
    ∃ (r : ℕ) (f : A →+ (Fin r → ℚ)) (u : ι → (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ)),
      (∀ x, f x = 0 ↔ IsOfFinAddOrder x) ∧ ∀ i x, f (α i x) = u i (f x) := by
  let V := ℚ ⊗[ℤ] A
  let e := (Module.finBasis ℚ V).equivFun
  let f := e.toLinearMap.toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ A 1).toAddMonoidHom
  let L (i : ι) := LinearMap.baseChange ℚ (α i).toIntLinearEquiv.toLinearMap
  refine ⟨_,f,fun i => e.toLinearMap.comp ((L i).comp e.symm.toLinearMap),?_,?_⟩
  · intro x
    change e ((1 : ℚ) ⊗ₜ[ℤ] x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective,rational_kernel]
  · intro i x
    change e ((1 : ℚ) ⊗ₜ[ℤ] α i x) = e (L i (e.symm (e ((1 : ℚ) ⊗ₜ[ℤ] x))))
    rw [e.symm_apply_apply]
    exact congrArg e (LinearMap.baseChange_tmul (α i).toIntLinearEquiv.toLinearMap (1:ℚ) x).symm

end Paper8.Abelian
