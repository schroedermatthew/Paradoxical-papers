import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Paper 7. Measurable partial maps with single-valued Borel graphs

The first projection embeds the graph measurably. Its range is the domain,
and projecting the graph restricted in the second coordinate computes the
inverse image of a measurable set on that domain.
-/

open Function Set

namespace Paper7.Bundle

/-- A single-valued Borel relation has Borel domain, and completing the
corresponding partial map by the identity gives a Borel map. -/
theorem graph {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (R : X → X → Prop) (mR : MeasurableSet {p : X × X | R p.1 p.2})
    (single : ∀ x y z, R x y → R x z → y = z) :
    (MeasurableSet {x | ∃ y, R x y}) ∧
      (∀ f : X → X, (∀ x, R x (f x) ∨ ((¬ ∃ y, R x y) ∧ f x = x)) → Measurable f) := by
  let S : Set (X × X) := {p | R p.1 p.2}
  let : StandardBorelSpace S := mR.standardBorel
  let p : S → X := fun q => q.val.1
  have mp : Measurable p := measurable_fst.comp measurable_subtypeVal
  have hp : MeasurableEmbedding p := by
    apply mp.measurableEmbedding
    rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨z,t⟩,ht⟩ e
    change x = z at e
    subst z
    exact Subtype.ext (Prod.ext rfl (single x y t hy ht))
  have domain : MeasurableSet {x | ∃ y, R x y} := by
    have e : {x | ∃ y, R x y} = range p := by
      ext x
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨⟨(x,y),hy⟩,rfl⟩
      · rintro ⟨q,rfl⟩
        exact ⟨q.val.2,q.property⟩
    rw [e]
    exact hp.measurableSet_range
  refine ⟨domain,?_⟩
  intro f hf A hA
  let T : Set S := {q | q.val.2 ∈ A}
  have mT : MeasurableSet T := (measurable_snd.comp measurable_subtypeVal) hA
  have e : f ⁻¹' A = p '' T ∪ ({x | ∃ y, R x y}ᶜ ∩ A) := by
    ext x
    constructor
    · intro hx
      rcases hf x with h|⟨h,eq⟩
      · exact .inl ⟨⟨(x,f x),h⟩,hx,rfl⟩
      · exact .inr ⟨h,eq ▸ (show f x ∈ A from hx)⟩
    · rintro (⟨q,hq,rfl⟩|⟨h,hx⟩)
      · rcases hf (p q) with h|⟨h,_⟩
        · change f (p q) ∈ A
          rw [single (p q) (f (p q)) q.val.2 h q.property]
          exact hq
        · exact (h ⟨q.val.2,q.property⟩).elim
      · rcases hf x with h'|⟨_,eq⟩
        · exact (h ⟨_,h'⟩).elim
        · rw [mem_preimage,eq]
          exact hx
  rw [e]
  exact (hp.measurableSet_image.mpr mT).union (domain.compl.inter hA)

end Paper7.Bundle
