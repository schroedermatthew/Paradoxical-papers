import Paper8.LabelsExpansion
import Mathlib.Combinatorics.Hall.Basic

/-! §1.1. Failure of the left Følner criterion gives two disjoint
copies of the group by finitely many piecewise left translations. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

/-- Each element lies in two different pieces, while the translated
pieces are pairwise disjoint. No countability assumption is needed. -/
theorem folner_hall {G : Type} [Group G] (h : ¬ LeftFolner G) :
    ∃ (I : Type) (_ : Fintype I) (g : I → G) (B : I → Set G),
      (∀ x : G, ∃ i j, i ≠ j ∧ x ∈ B i ∧ x ∈ B j) ∧
      ∀ i j x y, x ∈ B i → y ∈ B j → g i * x = g j * y → i = j := by
  obtain ⟨A,grow⟩ := expansion_of_not_leftFolner G h 2
  let options (p : Fin 2 × G) := A.image (fun a => a * p.2)
  have hall (s : Finset (Fin 2 × G)) : s.card ≤ (s.biUnion options).card := by
    let E := s.image Prod.snd
    have rows : s ⊆ (univ : Finset (Fin 2)) ×ˢ E := by
      intro p hp
      exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hp⟩
    have cols : A * E ⊆ s.biUnion options := by
      intro z hz
      obtain ⟨a,ha,x,hx,rfl⟩ := mem_mul.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨a,ha,rfl⟩⟩
    calc
      _ ≤ ((univ : Finset (Fin 2)) ×ˢ E).card := card_le_card rows
      _ = 2 * E.card := by rw [card_product,card_univ,Fintype.card_fin]
      _ ≤ (A * E).card := grow E
      _ ≤ _ := card_le_card cols
  obtain ⟨f,inj,choice⟩ := (all_card_le_biUnion_card_iff_exists_injective options).mp hall
  let I := Fin 2 × ↥A
  let g (i : I) := i.2.val
  let B (i : I) := {x : G | g i * x = f (i.1,x)}
  refine ⟨I,inferInstance,g,B,?_,?_⟩
  · intro x
    obtain ⟨a,ha,h₀⟩ := mem_image.mp (choice (0,x))
    obtain ⟨b,hb,h₁⟩ := mem_image.mp (choice (1,x))
    exact ⟨(0,⟨a,ha⟩),(1,⟨b,hb⟩),fun e => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst e),h₀,h₁⟩
  · intro i j x y hx hy eq
    have he : (i.1,x) = (j.1,y) := inj ((Eq.symm hx).trans (eq.trans hy))
    obtain ⟨hi,rfl⟩ := Prod.mk.inj he
    exact Prod.ext hi (Subtype.ext (mul_right_cancel eq))

end Paper8
