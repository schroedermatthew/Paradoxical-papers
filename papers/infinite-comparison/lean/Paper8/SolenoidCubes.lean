import Paper8.SolenoidSecond
import Paper8.SolenoidParameters
import Paper8.ExampleActions

/-! Closed cubes of all finite dimensions for the four compact spaces
in §§10 and 11. Only finitely many coordinates vary in each embedding. -/

open Paper8.Plane
open scoped Classical
noncomputable section
namespace Paper8

def Cubes (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, ∃ f : (Fin n → Set.Icc (0:ℝ) 1) → X, Topology.IsClosedEmbedding f

theorem Cubes.of_arc {A I X : Type} [TopologicalSpace A] [T2Space A] [Infinite I]
    [TopologicalSpace X] [T2Space X] (e : (I → A) → X)
    (he : Continuous e) (hi : Function.Injective e)
    (arc : Set.Icc (0:ℝ) 1 → A) (hc : Continuous arc) (ha : Function.Injective arc) :
    Cubes X := by
  intro n
  let ι : Fin n ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  let t : Set.Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let f (x : Fin n → Set.Icc (0:ℝ) 1) := Function.extend ι (arc ∘ x) (fun _ => arc t)
  have proj (x) (j : Fin n) : f x (ι j) = arc (x j) :=
    ι.injective.extend_apply _ _ _
  have cont : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j,rfl⟩ := h
      simp only [proj]
      exact hc.comp (continuous_apply j)
    · simp [f,h]
      exact continuous_const
  have inj : Function.Injective f := by
    intro x y eq
    funext j
    exact ha ((proj x j).symm.trans ((congrFun eq _).trans (proj y j)))
  exact ⟨e ∘ f,(he.comp cont).isClosedEmbedding (hi.comp inj)⟩

theorem circle_cubes (I : Type) [Infinite I] : Cubes (K I) := by
  let b := Classical.arbitrary Ends.Space
  refine Cubes.of_arc (I := I) (fun y => (b,y)) (continuous_const.prodMk continuous_id)
    (fun _ _ h => congrArg Prod.snd h) (fun r => (↑(r.val/2) : UnitAddCircle)) ?_ ?_
  · exact (AddCircle.continuous_mk' 1).comp (continuous_subtypeVal.div_const _)
  intro x y h
  have mem (r : Set.Icc (0:ℝ) 1) : r.val/2 ∈ Set.Ico (0:ℝ) (0+1) :=
    ⟨by linarith [r.property.1],by linarith [r.property.2]⟩
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem x) (mem y)).mp h
  exact Subtype.ext (by linarith)

namespace Solenoid

theorem first_cubes : Cubes (Ends.Space × (Q → S)) := by
  let : Infinite Q := Infinite.of_injective _ shear_injective
  let b := Classical.arbitrary Ends.Space
  exact Cubes.of_arc (I := Q) (fun y => (b,y)) (continuous_const.prodMk continuous_id)
    (fun _ _ h => congrArg Prod.snd h) (fun r => curve r.val)
    (curve_continuous.comp continuous_subtypeVal) (curve_injective.comp Subtype.val_injective)

theorem second_cubes : Cubes K₂ := by
  let b := Classical.arbitrary Ends.Space
  exact Cubes.of_arc (I := ℕ) (fun y => (b,y,(0:Column)))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    (fun _ _ h => congrArg (fun w : K₂ => w.2.1) h) (fun r => curve r.val)
    (curve_continuous.comp continuous_subtypeVal) (curve_injective.comp Subtype.val_injective)

end Solenoid
end Paper8
