import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Prod
import Paper8.LabelsDefs

/-! §2. Differences between moves with a common label and the required
open pieces. A piece for a particular move may be empty. -/

open Finset
open scoped Classical
noncomputable section

namespace Paper8
namespace Greedy

variable {J G L X : Type} [Group G]

def diffs (D : J → Finset G) (l : J → G → L) (i j : J) : Finset G :=
  ((D i ×ˢ D j).filter fun t => l i t.1 = l j t.2).image fun t => t.1⁻¹ * t.2

theorem mem_diffs {D : J → Finset G} {l : J → G → L} {i j : J} {g : G} :
    g ∈ diffs D l i j ↔ ∃ d ∈ D i, ∃ b ∈ D j, l i d = l j b ∧ d⁻¹*b = g := by
  simp only [diffs,mem_image,Prod.exists,mem_filter,mem_product]
  constructor
  · rintro ⟨d,b,⟨⟨hd,hb⟩,he⟩,rfl⟩
    exact ⟨d,hd,b,hb,he,rfl⟩
  · rintro ⟨d,hd,b,hb,he,rfl⟩
    exact ⟨d,b,⟨⟨hd,hb⟩,he⟩,rfl⟩

def Pieces [TopologicalSpace X] [MulAction G X] (D : J → Finset G) (l : J → G → L)
    (A U : J → Set X) (O : Set X) : Prop :=
  ∃ W : J → G → Set X,
    (∀ i, ∀ d ∈ D i, IsOpen (W i d) ∧ W i d ⊆ U i ∧ ∀ x ∈ W i d, d • x ∈ O) ∧
    (∀ i, ∀ x ∈ A i, ∃ d ∈ D i, x ∈ W i d) ∧
    ∀ i, ∀ d ∈ D i, ∀ j, ∀ b ∈ D j, l i d = l j b →
      ∀ x ∈ W i d, ∀ y ∈ W j b, d • x = b • y → i = j ∧ d = b

end Greedy

variable {G Q : Type} [Group G] [Group Q]

def kernelDiff (π : G →* Q) (D : Finset G) : Finset G :=
  Greedy.diffs (fun _ : Unit => D) (fun _ => π) () ()

theorem mem_kernelDiff {π : G →* Q} {D : Finset G} {g : G} :
    g ∈ kernelDiff π D ↔ ∃ d ∈ D, ∃ b ∈ D, π d = π b ∧ d⁻¹*b = g :=
  Greedy.mem_diffs

end Paper8
