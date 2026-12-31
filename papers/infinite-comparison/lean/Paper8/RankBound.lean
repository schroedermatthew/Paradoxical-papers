import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

/-! §7.4. A uniform bound on generators of finitely generated subgroups
passes to smaller subgroups and to homomorphic images. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8
variable {G R : Type} [Group G] [Group R]

/-- Prüfer rank at most r, in terms of finite lists in the ambient group. -/
def PruferBound (N : Subgroup G) (r : ℕ) : Prop :=
  ∀ F : Finset G, (∀ g ∈ F, g ∈ N) → ∃ T : Finset G, T.card ≤ r ∧
    Subgroup.closure (T : Set G) = Subgroup.closure (F : Set G)

/-- The corresponding bound in additive notation inside an abelian layer. -/
def AddBound (X : Type) [AddGroup X] (r : ℕ) : Prop :=
  ∀ F : Finset X, ∃ T : Finset X, T.card ≤ r ∧
    AddSubgroup.closure (T : Set X) = AddSubgroup.closure (F : Set X)

namespace PruferBound
variable {N : Subgroup G} {r : ℕ} (h : PruferBound N r)
include h

theorem mono {B : Subgroup G} (sub : B ≤ N) : PruferBound B r :=
  fun F hf => h F (fun g hg => sub (hf g hg))

theorem map (ρ : G →* R) : PruferBound (N.map ρ) r := by
  intro F hF
  choose f hf he using fun y : F => (show ∃ x ∈ N, ρ x = y.val from hF y.val y.property)
  let W := univ.image f
  have eq : ρ '' (W : Set G) = (F : Set R) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      rw [he]
      exact z.property
    · intro hy
      exact ⟨_,mem_image_of_mem f (mem_univ (⟨y,hy⟩ : F)),he _⟩
  obtain ⟨T,ht,et⟩ := h W (by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact hf z)
  refine ⟨T.image ρ,card_image_le.trans ht,?_⟩
  rw [coe_image,← MonoidHom.map_closure,et,MonoidHom.map_closure,eq]

theorem internal (F : Finset N) : ∃ T : Finset N, T.card ≤ r ∧
    Subgroup.closure (T : Set N) = Subgroup.closure (F : Set N) := by
  let W := F.image N.subtype
  have hw : (W : Set G) ⊆ N := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.property
  obtain ⟨T,ht,et⟩ := h W (fun _ hx => hw hx)
  have sub : Subgroup.closure (T : Set G) ≤ N := et ▸ (Subgroup.closure_le _).mpr hw
  let f (x : T) : N := ⟨x.val,sub (Subgroup.subset_closure x.property)⟩
  refine ⟨univ.image f,card_image_le.trans (by simpa using ht),?_⟩
  apply Subgroup.map_injective N.subtype_injective
  rw [MonoidHom.map_closure,MonoidHom.map_closure,← coe_image]
  have eq : N.subtype '' ((univ.image f : Finset N) : Set N) = (T : Set G) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    · intro hy
      exact ⟨_,mem_image_of_mem f (mem_univ (⟨y,hy⟩ : T)),rfl⟩
  rw [← coe_image] at eq
  rw [eq,← coe_image]
  exact et

theorem additive : AddBound (Additive N) r := by
  intro F
  obtain ⟨T,ht,et⟩ := h.internal (F.image Additive.toMul)
  refine ⟨T.image Additive.ofMul,card_image_le.trans ht,?_⟩
  apply AddSubgroup.toSubgroup'.injective
  rw [AddSubgroup.toSubgroup'_closure,AddSubgroup.toSubgroup'_closure]
  have e₁ : Additive.ofMul ⁻¹' (↑(T.image Additive.ofMul) : Set (Additive N)) = T := by
    rw [coe_image,Set.preimage_image_eq _ Additive.ofMul.injective]
  have e₂ : Additive.ofMul ⁻¹' (F : Set (Additive N)) = F.image Additive.toMul := by
    ext x
    simp
  rw [e₁,e₂]
  exact et

end PruferBound
end Paper8
