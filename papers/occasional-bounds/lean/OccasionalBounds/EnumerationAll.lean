import OccasionalBounds.CommonFiber
import OccasionalBounds.Enumeration

/-! # §2. Borel enumeration for arbitrary countable sections -/
noncomputable section
open Set MeasureTheory
namespace OccasionalBounds

namespace Uniformization
variable {D X : Type} [MeasurableSpace D] [MeasurableSpace X]

/-- Lusin–Novikov in the form needed here. A countable-to-one Borel map is
injective on the pieces of a countable Borel cover. -/
theorem decompose [StandardBorelSpace D] [StandardBorelSpace X] {f : D → X}
    (hf : Measurable f) (cnt : ∀ y, {x | f x = y}.Countable) :
    ∃ M : Mask f, ∀ x, ∃ n, x ∈ M.part n := by
  let := upgradeStandardBorel D
  let := upgradeStandardBorel X
  have pol : PolishSpace D := inferInstance
  obtain ⟨t,le,cf,pt⟩ := hf.exists_continuous
  have new : @BorelSpace D t _ :=
    ⟨(eq_borel_upgradeStandardBorel D).trans (borel_eq_borel_of_le pt pol le).symm⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable D
  by_contra! miss
  have h : ∀ M : Mask f, ∃ z, M.avoids z := miss
  obtain ⟨A⟩ := make_tree hf h
  exact Tree.impossible cf cnt A

end Uniformization

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- Borel graph and countable classes, without a sequence of selectors. -/
def CountableBorel (E : Setoid X) : Prop :=
  Measurable (fun z : X × X => E.r z.1 z.2) ∧ ∀ x, {y | E.r x y}.Countable

theorem Listing.countableBorel [MeasurableEq X] (D : Listing E) : CountableBorel E :=
  ⟨D.measurable,fun x => by rw [← D.range_eq]; exact countable_range _⟩

/-- [K, Theorem 18.10] for a countable Borel equivalence relation. -/
theorem CountableBorel.listed [StandardBorelSpace X] (h : CountableBorel E) :
    Nonempty (Listing E) := by
  let R := {z : X × X | E.r z.1 z.2}
  have mr : MeasurableSet R := h.1.setOf
  let : StandardBorelSpace R := mr.standardBorel
  let f (z : R) := z.val.1
  have m : Measurable f := measurable_fst.comp measurable_subtypeVal
  have cnt (x : X) : {a | f a = x}.Countable := by
    let : Countable {y | E.r x y} := (h.2 x).to_subtype
    let g : {a | f a = x} → {y | E.r x y} := fun a => ⟨a.val.val.2,by
      change E.r x a.val.val.2
      exact Eq.mp (congrArg (fun y => E.r y a.val.val.2) (show f a.val = x from a.prop)) a.val.prop⟩
    apply Set.countable_coe_iff.mp
    apply Function.Injective.countable (f := g)
    exact fun a b e => Subtype.ext (Subtype.ext (Prod.ext
      ((show f a.val = x from a.prop).trans (show f b.val = x from b.prop).symm)
      (congrArg Subtype.val e)))
  obtain ⟨M,cover⟩ := Uniformization.decompose m cnt
  let P (n : ℕ) := Subtype.val '' M.part n
  refine listed_of_cover P (fun i => (MeasurableEmbedding.subtypeVal mr).measurableSet_image.mpr
    (M.borel i)) ?_ ?_
  · intro i x
    apply Set.Subsingleton.finite
    rintro a ⟨u,hu,eu⟩ b ⟨v,hv,ev⟩
    have e : f u = f v := (congrArg Prod.fst eu).trans (congrArg Prod.fst ev).symm
    have uv := M.inj i hu hv e
    exact congrArg Prod.snd (eu.symm.trans ((congrArg Subtype.val uv).trans ev))
  · intro x y
    constructor
    · intro e
      obtain ⟨i,hi⟩ := cover ⟨(x,y),e⟩
      exact ⟨i,_,hi,rfl⟩
    · rintro ⟨i,a,_,ha⟩
      change (x,y) ∈ R
      rw [← ha]
      exact a.prop

end OccasionalBounds
