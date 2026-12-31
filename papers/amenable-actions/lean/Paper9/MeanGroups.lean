import Paper9.MeanLift
import Mathlib.GroupTheory.QuotientGroup.Basic
import Paper9.EmbedAbelian

/-! The amenability hypotheses in §§8–9, using the same left
Følner convention throughout. -/
open Finset
open scoped Pointwise Classical
noncomputable section
namespace Paper9.Amenable
variable {G : Type} [Group G]

theorem directed (h : ∀ T : Finset G, ∃ (K : Type) (_ : Group K) (f : K →* G),
    Function.Injective f ∧ Amenable K ∧ ∀ t ∈ T, ∃ u, f u = t) : Amenable G := by
  intro T one ε pos
  obtain ⟨K,_,f,i,a,l⟩ := h T
  choose! k hk using l
  let S := insert 1 (T.image k)
  obtain ⟨F,p,b⟩ := a S (mem_insert_self _ _) ε pos
  refine ⟨F.image f,p.image _,?_⟩
  have sub : T * F.image f ⊆ (S*F).image f := by
    intro x hx
    obtain ⟨t,m,y,n,rfl⟩ := mem_mul.mp hx
    obtain ⟨z,r,rfl⟩ := mem_image.mp n
    exact mem_image.mpr ⟨_,mem_mul.mpr ⟨_,mem_insert_of_mem (mem_image_of_mem k m),_,r,rfl⟩,
      by rw [map_mul,hk t m]⟩
  apply lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub))
  rw [card_image_of_injective _ i,card_image_of_injective _ i]
  exact b

theorem transport {K : Type} [Group K] (f : G ≃* K) (h : Amenable G) : Amenable K :=
  directed fun _ => ⟨G,inferInstance,f.toMonoidHom,f.injective,h,fun t _ => f.surjective t⟩

theorem local_groups (h : ∀ H : Subgroup G, IsMulFG H → Amenable H) : Amenable G := by
  apply directed
  intro T
  let H := Subgroup.closure (T : Set G)
  have fg : IsMulFG H := Subgroup.isMulFG_iff.mpr ⟨T,rfl⟩
  exact ⟨H,inferInstance,H.subtype,H.subtype_injective,h H fg,fun t ht =>
    ⟨⟨t,Subgroup.subset_closure ht⟩,rfl⟩⟩

theorem product {K : Type} [Group K] (h : Amenable G) (k : Amenable K) :
    Amenable (G × K) := by
  let f := MonoidHom.fst G K
  have sur : Function.Surjective f := fun x => ⟨(x,1),rfl⟩
  let z : K →* f.ker := (MonoidHom.inr G K).codRestrict _ (fun _ => rfl)
  have i : Function.Injective z := fun x y e =>
    congrArg (fun q : f.ker => q.val.2) e
  have r : Function.Surjective z := by
    rintro ⟨⟨x,y⟩,u⟩
    have e : x = 1 := u
    exact ⟨y,Subtype.ext (Prod.ext e.symm rfl)⟩
  apply extension f.ker
  · exact transport (MulEquiv.ofBijective z ⟨i,r⟩) k
  exact transport (QuotientGroup.quotientKerEquivOfSurjective f sur).symm h

end Paper9.Amenable

namespace Paper9
variable {G : Type} [Group G]

theorem Polycyclic.amenable (p : Polycyclic G) : Amenable G := by
  induction p with
  | trivial => exact Amenable.of_finite
  | step H _ ih => exact Amenable.extension H ih Amenable.cyclic

theorem VirtuallyPolycyclic.amenable (p : VirtuallyPolycyclic G) : Amenable G := by
  obtain ⟨H,_,a⟩ := p
  exact Amenable.index H a.amenable

theorem LocallyVirtuallyPolycyclic.amenable (p : LocallyVirtuallyPolycyclic G) : Amenable G :=
  Amenable.local_groups fun H h => (p H h).amenable

theorem LocallyFiniteGroup.amenable (p : LocallyFiniteGroup G) : Amenable G := by
  apply Amenable.local_groups
  intro H h
  obtain ⟨T,e⟩ := Subgroup.isMulFG_iff.mp h
  have : Finite H := by rw [← e]; exact (p T).to_subtype
  exact Amenable.of_finite

theorem Amenable.comm (A : Type) [CommGroup A] : Amenable A :=
  Amenable.local_groups fun H _ => (Polycyclic.abelian H).amenable

end Paper9
