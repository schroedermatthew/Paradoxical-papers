import Paper6.InsertActualBoard
import Paper6.FlowResidual
import Paper6.FlowReserved

/-! # §7.1. From incident Case I coordinates to the completion problem

The outgoing list at the root splits into fixed traversals, forward
arrow slots and incoming arrows in reverse. Move the base point to
read the latter in the same convention as the reserved-slot update.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board

variable {Γ B X : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)

local notation "G" => A.network S hs H inc stay

section Inputs
variable [TopologicalSpace X] [MulAction Γ X] (p : C(X,B)) (P : Set X)

/-- A partial assignment equal to the compatible prescriptions on
incident edges and zero on all remaining slots. -/
structure PartialI (C : ℕ → ℕ) (k h : ℕ) (f : X → Traversal Γ S m → ℤ) : Prop where
  bound : ∀ x ∉ P, (((G (p x)).out 1).filter fun e => ((G (p x)).dst e)⁻¹ • x ∈ P).card ≤ h
  hf : ∀ x, (G (p x)).valid (C k) (f x)
  loops : ∀ x e, (G (p x)).src e = (G (p x)).dst e → f x e = 0
  inside : ∀ x ∈ P, (G (p x)).divergence (f x) 1 = (k:ℤ)+1
  zero : ∀ x ∉ P, ∀ e ∈ (G (p x)).out 1, ((G (p x)).dst e)⁻¹ • x ∉ P → f x e = 0
  eqv : ∀ x g e, f (g • x) (move g e) = f x e

end Inputs

end Paper6.Flow.Graph
