import Paper7.Packing

/-! # Paper 7, §2.3. Relative clopen packings and the distinguished piece

The code is defined on the ambient space. Only its restriction to B
is used. This lets the group act on X without assuming B invariant.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Stone

def Pack (G : Type) {X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    (B : Set X) (i j : ℕ) : Prop :=
  ∃ l : Code G X i j, IsLocallyConstant l ∧
    MapsTo (dispatch l) (B ×ˢ univ) (B ×ˢ univ) ∧ InjOn (dispatch l) (B ×ˢ univ)

def Split (G : Type) {X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    (B : Set X) (m : ℕ) : Prop :=
  ∃ (D : Set X) (u : G × Fin m) (l : X → G × Fin m),
    IsOpen D ∧ D ⊆ B ∧ (∀ x ∈ D, l x = u) ∧ (range l).Finite ∧
    (∀ t, IsClosed ((B \ D) ∩ {x | l x = t})) ∧
    BijOn (fun x => ((l x).1 • x,(l x).2)) B (B ×ˢ univ)

end Paper7.Stone
