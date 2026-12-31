import Mathlib.Topology.Category.LightProfinite.Injective
import Paper5.FixedOrbit

/-!
# Extending a boundary equation

An integral coboundary on the boundary lifts to a coboundary on the
compactification. Subtract the lift from the constant to obtain a defect
supported where one of finitely many vertices is marked.
-/

noncomputable section
namespace Paper5.Fixed

open Paper4 Scale Set TopologicalSpace

section Extension
variable {Γ X W : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace W]
    [CompactSpace X]
    [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
    (e : C(X,W)) (he : Function.Injective e)

include he in
theorem extend_map (f : C(X,ℤ)) : ∃ F : C(W,ℤ), F.comp e = f := by
  let S := insert (0 : ℤ) (range f)
  let _ : Finite S := ((isCompact_range f.continuous).finite_of_discrete.insert 0).to_subtype
  let t : X → S := fun x => ⟨f x, mem_insert_of_mem _ (mem_range_self x)⟩
  obtain ⟨g, hg, _, he⟩ := Profinite.exists_lift_of_finite_of_injective_of_surjective
    e e.continuous he (fun _ : S => ()) (fun _ => ⟨⟨0, mem_insert _ _⟩, rfl⟩)
    t (f.continuous.subtype_mk _) (fun _ => ()) continuous_const rfl
  exact ⟨⟨fun w => (g w).1, continuous_subtypeVal.comp hg⟩,
    ContinuousMap.ext (fun x => congrArg Subtype.val (congrFun he x))⟩

variable [MulAction Γ W] [ContinuousConstSMul Γ W] [MulAction Γ X] [ContinuousConstSMul Γ X]

include he in
theorem extend_difference (heq : ∀ (g : Γ) x, e (g • x) = g • e x)
    {f : C(X, ℤ)} (hf : f ∈ differences Γ X) :
    ∃ F ∈ differences Γ W, F.comp e = f := by
  induction hf using AddSubgroup.closure_induction with
  | mem f h =>
    obtain ⟨g, h, rfl⟩ := h
    obtain ⟨H, rfl⟩ := extend_map e he h
    refine ⟨H - pull g H, sub_pull_mem _ _, ?_⟩
    ext x
    simp [heq]
  | zero => exact ⟨0, (differences Γ W).zero_mem, rfl⟩
  | add _ _ _ _ ih ij =>
    obtain ⟨F, hF, rfl⟩ := ih
    obtain ⟨G, hG, rfl⟩ := ij
    exact ⟨F + G, (differences Γ W).add_mem hF hG, rfl⟩
  | neg _ _ ih =>
    obtain ⟨F, hF, rfl⟩ := ih
    exact ⟨-F, (differences Γ W).neg_mem hF, rfl⟩

end Extension

end Paper5.Fixed
