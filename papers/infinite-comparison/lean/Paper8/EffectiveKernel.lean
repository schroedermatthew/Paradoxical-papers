import Mathlib.GroupTheory.GroupAction.Basic
import Paper8.GrowthDefs
import Paper8.LocalKernel

/-! Section 4.2. Passing to the image of (π, action) kills exactly
those elements of the kernel acting trivially. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8

variable {G H Q X : Type} [Group G] [Group H] [Group Q]

lemma wordBall.image (f : G →* H) (S : Finset G) (n : ℕ) :
    (wordBall S n).image f = wordBall (S.image f) n := by
  simp only [wordBall,image_pow,image_insert,map_one,image_union,image_inv]

/-- Quotienting by a subgroup of the kernel preserves the same degree
bound. A section of f is needed only on the finite generating set. -/
theorem PolyKernel.descend {π : G →* Q} {b : ℕ → ℕ} (hg : PolyKernel π b)
    (f : G →* H) (hf : Function.Surjective f) (ρ : H →* Q)
    (comm : ∀ g, ρ (f g) = π g) : PolyKernel ρ b := by
  intro r S hcard hs
  choose lift eq using hf
  let T := S.image lift
  have ht : T.image f = S := by
    rw [show T = S.image lift from rfl,image_image,show f ∘ lift = id from funext eq,image_id]
  have hk (g : G) (h : g ∈ T) : π g = 1 := by
    rw [← comm]
    exact hs _ (ht ▸ mem_image_of_mem f h)
  obtain ⟨C,hC⟩ := hg r T (card_image_le.trans hcard) hk
  refine ⟨C,fun n hn => ?_⟩
  rw [← ht,← wordBall.image]
  exact card_image_le.trans (hC n hn)

namespace Effective

variable [MulAction G X] (π : G →* Q)

def pair (X : Type) [MulAction G X] : G →* Q × Equiv.Perm X :=
  π.prod (MulAction.toPermHom G X)

abbrev Image (X : Type) [MulAction G X] := (pair π X).range

def projection (X : Type) [MulAction G X] : Image π X →* Q :=
  (MonoidHom.fst _ _).comp (Image π X).subtype

def push (X : Type) [MulAction G X] : G →* Image π X := (pair π X).rangeRestrict

lemma onto (X : Type) [MulAction G X] : Function.Surjective (push π X) :=
  (pair π X).rangeRestrict_surjective

lemma commute (g : G) : projection π X (push π X g) = π g := rfl

lemma projection_onto (X : Type) [MulAction G X] (hs : Function.Surjective π) :
    Function.Surjective (projection π X) := by
  intro q
  obtain ⟨g,rfl⟩ := hs q
  exact ⟨push π X g,rfl⟩

end Effective
end Paper8
