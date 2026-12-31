import Mathlib.LinearAlgebra.Basis.VectorSpace
import Paper8.AbelianProjection
import Paper8.AbelianOperators

/-! §6.1. A single bound works simultaneously for every cyclic direction
and every length. Evaluate the fixed finite-dimensional space of operators
at the direction in question, then apply the projected covering estimate. -/

open Finset
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8
variable {Γ : Type} [Group Γ] (A : Subgroup Γ) [A.Normal] [IsMulCommutative A]
    (S : Finset Γ)

open Abelian

theorem Abelian.rat_basis (W : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] :
    ∃ r : ℕ, Nonempty (W ≃ₗ[ℚ] (Fin r → ℚ)) :=
  ⟨_,⟨(Module.finBasis ℚ W).equivFun⟩⟩

theorem one_direction
    (ht : ∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set Γ) => g.val * x * g.val⁻¹).Finite)
    (op : FiniteOperatorSpan A S) :
    ∃ J : ℕ, 0 < J ∧ ∀ c ∈ A, ∀ l : ℕ,
      ∃ B : Finset Γ, B.Nonempty ∧ (∀ b ∈ B, b ∈ A) ∧
        ∀ s ∈ S, ((univ.image fun j : Fin l => c^j.val) * B⁻¹ * {s} * B).card ≤ J * B.card := by
  let : FiniteDimensional ℚ (space A S) := op
  obtain ⟨r,⟨e⟩⟩ := rat_basis (space A S)
  let u (s : S) := e.toLinearMap.comp ((shift A S s).comp e.symm.toLinearMap)
  obtain ⟨J,hJ,good⟩ := projected_sumset (rat A)
    (fun x => (rational_kernel x).mp) _ (torsion_orbits A S ht) (fun s => operator A s.val)
    (fun s x => rat_act A s.val x) u
  refine ⟨J,hJ,fun c hc l => ?_⟩
  let a : Additive A := Additive.ofMul ⟨c,hc⟩
  let E := (ev A S (rat A a)).comp e.symm.toLinearMap
  have comm (s : S) (x) : operator A s.val (E x) = E (u s x) := by
    change _ = ev A S (rat A a) (e.symm (e (shift A S s (e.symm x))))
    rw [e.symm_apply_apply]
    rfl
  let w (j : Fin l) := j.val • a
  let W := univ.image w
  have hit (z) (hz : z ∈ W) : rat A z ∈ Set.range E := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    let id : space A S := ⟨LinearMap.id,id_mem A S⟩
    refine ⟨e (j.val • id),?_⟩
    change ev A S (rat A a) (e.symm (e (j.val • id))) = rat A (j.val • a)
    rw [e.symm_apply_apply,map_nsmul,map_nsmul]
    rfl
  obtain ⟨B,hB,_,bound⟩ := good E comm W hit
  refine ⟨B.image (val A),hB.image _,?_,fun s hs => ?_⟩
  · intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact x.toMul.property
  · rw [card_image_of_injective _ (val_inj A)]
    have lift : ∀ z ∈ (univ.image fun j : Fin l => c^j.val), ∃ v ∈ W, val A v = z := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact ⟨w j,mem_image_of_mem w hj,rfl⟩
    refine (transport A lift s).trans ?_
    have eq : (fun a b : Additive A => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Additive A)) := Subsingleton.elim _ _
    have hb := bound ⟨s,hs⟩
    rw [eq] at hb
    exact hb

end Paper8
