import Paper5.ReductionBoundary
import Paper5.ColorCut

/-! # The Cayley components for §14

The steps used in a period equation can be prescribed in advance.
Adjoin them to an expansion witness and delete the identity. Unless
the group has a free subgroup of rank two, every component of this
larger graph has one end. This permits the use of a free period model
of the ambient group directly in §14.1.
-/

namespace Paper5.Reduction

open Classical Finset Cayley
open scoped Pointwise
variable {G : Type} [Group G] {S : Finset G}

structure Ambient (S : Finset G) : Prop where
  ne : (1 : G) ∉ S
  symm : ∀ s ∈ S, s⁻¹ ∈ S
  left : ∀ F : Finset G, 4 * F.card ≤ (S * F).card
  one : OneEnd (Subgroup.closure (S : Set G))

theorem restrict (S : Finset G) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (hl : ∀ F : Finset G, 4 * F.card ≤ (S * F).card) :
    ∃ T : Finset (Subgroup.closure (S : Set G)), Expands T ∧
      ∀ s, s ∈ T ↔ s.val ∈ S := by
  let H := Subgroup.closure (S : Set G)
  let _ : DecidableEq H := Classical.typeDecidableEq H
  let T := (S.finite_toSet.preimage H.subtype_injective.injOn).toFinset
  have sm (x : H) : x ∈ T ↔ (x.val ∈ S) := Set.Finite.mem_toFinset _
  have gen : Subgroup.closure (T : Set H) = ⊤ := by
    unfold T
    rw [Set.Finite.coe_toFinset]
    exact Subgroup.closure_preimage_eq_top _
  refine ⟨T,⟨gen,fun s h => (sm _).mpr (hs _ ((sm _).mp h)),?_⟩,sm⟩
  intro F
  have sub : S * (F.image H.subtype) ⊆ (T * F).image H.subtype := by
    intro z hz
    obtain ⟨s,h,x,hx,rfl⟩ := mem_mul.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    let t : H := ⟨s,Subgroup.subset_closure h⟩
    exact mem_image.mpr ⟨t*y,mem_mul.mpr ⟨t,(sm _).mpr h,y,hy,rfl⟩,rfl⟩
  have a := (hl (F.image H.subtype)).trans (card_le_card sub)
  simp only [card_image_of_injective _ H.subtype_injective] at a
  exact a

theorem ambient (hg : ¬Paper1.IsAmenable G) (hn : NoFree G) (T : Finset G) :
    ∃ S : Finset G, Ambient S ∧ ∀ t ∈ T, t ≠ 1 → t ∈ S := by
  obtain ⟨K,_,hi,hk⟩ := Paper1.exists_symmetric_expansion hg 5
  let S := (K ∪ T ∪ T⁻¹).erase 1
  have symm (s) (h : s ∈ S) : s⁻¹ ∈ S := by
    obtain ⟨n,t⟩ := mem_erase.mp h
    refine mem_erase.mpr ⟨inv_ne_one.mpr n,?_⟩
    simp only [mem_union] at t ⊢
    rcases t with (a | a) | a
    · exact .inl (.inl (hi _ a))
    · exact .inr (mem_inv.mpr ⟨_,a,rfl⟩)
    · obtain ⟨u,hu,rfl⟩ := mem_inv.mp a
      rw [inv_inv]
      exact .inl (.inr hu)
  have left (F : Finset G) : 4 * F.card ≤ (S * F).card := by
    have sub : K • F ⊆ F ∪ S * F := by
      intro x hx
      obtain ⟨s,hs,y,hy,rfl⟩ := mem_smul.mp hx
      by_cases h : s = 1
      · subst s
        simpa using mem_union_left (S * F) hy
      exact mem_union_right _ (mem_mul.mpr
        ⟨s,mem_erase.mpr ⟨h,mem_union_left _ (mem_union_left _ hs)⟩,y,hy,rfl⟩)
    have h := (hk F).trans ((card_le_card sub).trans (card_union_le _ _))
    omega
  refine ⟨S,⟨notMem_erase _ _,symm,left,?_⟩,fun t h n =>
    mem_erase.mpr ⟨n,mem_union_left _ (mem_union_right _ h)⟩⟩
  obtain ⟨U,e,_⟩ := restrict S symm left
  exact hn.oneEnd_of_expands e

theorem Ambient.right_four (a : Ambient S) (F : Finset G) : 4 * F.card ≤ (F * S).card := by
  have h := a.left F⁻¹
  rw [card_inv] at h
  have sub : S * F⁻¹ ⊆ (F * S)⁻¹ := by
    intro z hz
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_mul.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hx
    exact mem_inv.mpr ⟨y*s⁻¹,mem_mul.mpr ⟨_,hy,_,a.symm _ hs,rfl⟩,by simp⟩
  have t := h.trans (card_le_card sub)
  rw [card_inv] at t
  omega

theorem Ambient.right (a : Ambient S) (F : Finset G) : 2 * F.card ≤ (F * S).card := by
  have := a.right_four F
  omega

theorem Ambient.boundary_ge (a : Ambient S) (U : Finset G) : (U.card : ℝ) ≤ boundary S U := by
  let D := arcs S U (U : Set G)ᶜ
  have sub : U * S ⊆ U ∪ D.image (fun e => e.1*e.2) := by
    intro z hz
    obtain ⟨x,hx,s,hs,rfl⟩ := mem_mul.mp hz
    by_cases h : x*s ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr
      ⟨(x,s),(mem_arcs _ _ _ _ _).mpr ⟨⟨hx,hs⟩,h⟩,rfl⟩)
  have h := (a.right U).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
  change (U.card : ℝ) ≤ D.card
  exact_mod_cast (by omega : U.card ≤ D.card)

end Paper5.Reduction
