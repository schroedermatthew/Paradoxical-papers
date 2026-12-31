import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Paper8.TowerDefs
import Paper8.LabelsExpansion

/-! §9.1. Direct expansion from disjoint levels of a paradoxical tower. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

theorem Towers.expansion {Q : Type} [Group Q] [Infinite Q] {p : ℕ} (t : Towers Q p) :
    Expansion Q := by
  intro M
  let T := (univ : Finset (Fin M)).image (Infinite.natEmbedding Q ∘ Fin.val)
  have tc : T.card = M := by
    rw [show T = _ from rfl, card_image_of_injective _ ((Infinite.natEmbedding Q).injective.comp
      Fin.val_injective), card_univ, Fintype.card_fin]
  obtain ⟨B,q,disj,cover⟩ := t T
  choose i x hx he using cover
  let A := (T ×ˢ univ).image fun u : Q × Fin p => u.1 * (q u.2)⁻¹
  refine ⟨A,fun E => ?_⟩
  let f (u : Q × Q) := u.1 * x u.2
  have inj : Set.InjOn f (↑(T ×ˢ E) : Set (Q × Q)) := by
    rintro ⟨a,e⟩ ha ⟨b,d⟩ hb eq
    obtain ⟨rfl,hi⟩ := disj a (mem_product.mp ha).1 b (mem_product.mp hb).1 _ _
      _ (hx e) _ (hx d) eq
    have hxed : x e = x d := mul_left_cancel eq
    exact Prod.ext rfl ((he e).symm.trans (by rw [hi,hxed,he]))
  have sub : (T ×ˢ E).image f ⊆ A * E := by
    intro z hz
    obtain ⟨⟨a,e⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,he'⟩ := mem_product.mp h
    refine mem_mul.mpr ⟨_,mem_image.mpr ⟨(a,i e),mem_product.mpr ⟨ha,mem_univ _⟩,rfl⟩,
      e,he',?_⟩
    change a * (q (i e))⁻¹ * e = a * x e
    rw [mul_assoc, inv_mul_eq_iff_eq_mul.mpr (he e).symm]
  simpa only [card_image_of_injOn inj, card_product, tc] using card_le_card sub

end Paper8
