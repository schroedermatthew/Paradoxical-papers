import Paper9.CutDefs
import Paper9.EmbedQuotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! §8, Theorem 22. Finite clopen covers with motion labels.
Compatibility records equality of anchors as an identity in H.
This combines the two requirements from CJMST §6. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

structure Tile (N : Subgroup H) (X : Type) [TopologicalSpace X] where
  U : Set X
  cl : IsClopen U
  a : X → H
  lc : IsLocallyConstant a
  fin : (range a).Finite
  mem : ∀ x, a x ∈ N

def Tile.ok (p : Tile N X) (D : Finset H) :=
  ∀ g ∈ D, ∀ x ∈ p.U, g • x ∈ p.U → p.a (g • x) * g = p.a x

def Good (N : Subgroup H) (X : Type) [TopologicalSpace X] [MulAction H X] :=
  ∀ C : Finset H, ∃ b : ℕ, ∀ S : Finset H, (∀ s ∈ S, s ∈ N) →
    ∃ p : Fin b → Tile N X, (∀ i, (p i).ok (C*S)) ∧ ∀ x, ∃ i, x ∈ (p i).U

structure Marks (N : Subgroup H) (k : ℕ) (X : Type) [TopologicalSpace X] where
  c : X → Option (Fin (k+1))
  a : X → H
  lc : IsLocallyConstant c
  la : IsLocallyConstant a
  fin : (range a).Finite
  mem : ∀ x, a x ∈ N

def Marks.covers (p : Marks N k X) (B : Finset H) (x : X) :=
  ∃ b ∈ B, p.c (b • x) ≠ none

variable [N.Normal]

def Near (N : Subgroup H) [N.Normal] (B : Finset H) (g : H) :=
  ∃ b ∈ B, (g : H ⧸ N) = b

def Marks.safe (p : Marks N k X) (B E : Finset H) :=
  ∀ g ∈ E, ∀ x, p.c x ≠ none → p.c (g • x) ≠ none →
    (p.c x = p.c (g • x) ∨ Near N B g) →
    p.c x = p.c (g • x) ∧ p.a (g • x) * g = p.a x

def Packed (N : Subgroup H) [N.Normal] (B D : Finset H) (k : ℕ) :=
  ∃ col : H → Fin k, ∀ u ∈ D, ∀ v ∈ D, col u = col v → Near N B (u*v⁻¹)

def Over (N : Subgroup H) [N.Normal] (D E : Finset H) := ∀ g ∈ E, Near N D g

def Sym (D : Finset H) := ∀ g ∈ D, g⁻¹ ∈ D

def Patch (p : Tile N X) (E : Finset H) := p.ok (E⁻¹ * E)

def Clip (L : Finset H) (N : Subgroup H) (V : Set X) :=
  ∀ g ∈ L, ∀ x ∈ V, g • x ∈ V → g ∈ N

omit [N.Normal] in
lemma Tile.inside (p : Tile N X) (h : p.ok D) : Clip D N p.U := by
  intro g m x u v
  have e := N.mul_mem (N.inv_mem (p.mem (g • x))) (p.mem x)
  rwa [← h g m x u v,inv_mul_cancel_left] at e

end Paper9.Dim
