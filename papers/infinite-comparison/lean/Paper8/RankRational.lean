import Paper8.RankBound
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! §7.4. Bounding generators bounds rational dimension. First express
a finite list of tensors using a common finite list of group elements,
then replace that list by generators of its subgroup. -/

open Finset TensorProduct Submodule
open scoped Classical
noncomputable section
namespace Paper8.AddBound
variable {X : Type} [AddCommGroup X] {r : ℕ}

private def rational (X : Type) [AddCommGroup X] : X →+ (ℚ ⊗[ℤ] X) :=
  (TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom

private theorem supports (v : ℚ ⊗[ℤ] X) :
    ∃ F : Finset X, v ∈ span ℚ (rational X '' (F : Set X)) := by
  induction v using TensorProduct.inductionOn with
  | tmul q x =>
    refine ⟨{x},?_⟩
    have h : rational X x ∈ span ℚ (rational X '' (↑({x} : Finset X) : Set X)) :=
      subset_span (Set.mem_image_of_mem _ (mem_singleton_self _))
    have h' := (span ℚ (rational X '' (↑({x} : Finset X) : Set X))).smul_mem q h
    change q • ((1 : ℚ) ⊗ₜ[ℤ] x) ∈ _ at h'
    rwa [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at h'
  | add u v hu hv =>
    obtain ⟨F,hF⟩ := hu
    obtain ⟨T,hT⟩ := hv
    refine ⟨F ∪ T,add_mem ?_ ?_⟩
    · exact span_mono (Set.image_mono (fun _ hx => mem_union_left _ hx)) hF
    · exact span_mono (Set.image_mono (fun _ hx => mem_union_right _ hx)) hT

theorem rational_rank (h : AddBound X r) : Module.rank ℚ (ℚ ⊗[ℤ] X) ≤ r := by
  apply _root_.rank_le
  intro S hs
  choose F hF using fun z : S => supports z.val
  let U := univ.biUnion F
  obtain ⟨T,ht,et⟩ := h U
  let M := span ℚ (rational X '' (T : Set X))
  have contain : AddSubgroup.closure (U : Set X) ≤ M.toAddSubgroup.comap (rational X) := by
    rw [← et]
    apply (AddSubgroup.closure_le _).mpr
    exact fun x hx => show rational X x ∈ M from subset_span (Set.mem_image_of_mem _ hx)
  have inside : span ℚ (Set.range fun z : S => z.val) ≤ M := by
    apply span_le.mpr
    rintro _ ⟨z,rfl⟩
    have le : span ℚ (rational X '' (F z : Set X)) ≤ M := by
      apply span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      have xu : x ∈ U := mem_biUnion.mpr ⟨z,mem_univ _,hx⟩
      exact contain (AddSubgroup.subset_closure xu)
    exact le (hF z)
  let : Module.Finite ℚ M := Module.Finite.span_of_finite ℚ (T.finite_toSet.image _)
  have lower := Submodule.finrank_mono inside
  rw [finrank_span_eq_card hs,Fintype.card_coe] at lower
  refine lower.trans (le_trans ?_ ht)
  have upper := finrank_span_finset_le_card (R := ℚ) (T.image (rational X))
  rw [coe_image] at upper
  exact upper.trans card_image_le

theorem finite_rank (h : AddBound X r) : FiniteDimensional ℚ (ℚ ⊗[ℤ] X) :=
  Module.finite_of_rank_le_nat (rational_rank h)

end Paper8.AddBound
