import RandomFinitePartitions.Overlap

/-! # §3.2. A fixed radius gives a single height for every center -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

variable [StandardBorelSpace X] {B : Geometry E} {r : ℕ}
namespace Palette
variable (U : Palette B r) (p : Kernel E) (S : ℕ)

def flat (x : X) (c : C) :=
  if c.1 = S ∧ U.fits c x (U.center c x) then p.p x (U.center c x) else 0

theorem flat_nonneg (x : X) (c : C) : 0 ≤ U.flat p S x c := ite_nonneg (p.pos _ _) le_rfl

theorem flat_value {x z : X} (h : z ∈ B.W S x) :
    U.flat p S x (S,U.paint S z) = p.p x z := by
  have m : U.fits (S,U.paint S z) x z := ⟨h,rfl⟩
  rw [flat,U.decoded m,ite_eq_left ⟨rfl,m⟩]

theorem flat_measurable (c : C) : Measurable fun x => U.flat p S x c := by
  have m := U.center_measurable c
  have l : Measurable fun x => c.1 = S ∧ U.fits c x (U.center c x) :=
    measurable_const.and (((B.borel _).comp (measurable_id.prodMk m)).and
      (((U.test _).comp m).eq measurable_const))
  exact Measurable.ite l.setOf (p.test.comp (measurable_id.prodMk m)) measurable_const

def tag (x : X) (z : ↥(B.W S x)) : C := (S,U.paint S z.val)

omit [StandardBorelSpace X] in
theorem tag_inj (x : X) : Function.Injective (U.tag S x) := by
  intro s t e
  have k : U.fits (U.tag S x t) x s.val := ⟨s.prop,congrArg Prod.snd e⟩
  exact Subtype.ext (U.agree (B.self _ _) k ⟨t.prop,rfl⟩)

variable {S} (off : ∀ x z, z ∉ B.W S x → p.p x z = 0)
include off

theorem flat_total (x : X) : HasSum (U.flat p S x) 1 := by
  have o (c : C) (n : c ∉ range (U.tag S x)) : U.flat p S x c = 0 := by
    apply ite_eq_right
    rintro ⟨rfl,h⟩
    exact n ⟨⟨_,h.1⟩,Prod.ext rfl h.2⟩
  have eq : U.flat p S x ∘ U.tag S x = fun z : ↥(B.W S x) => p.p x z.val :=
    funext fun z => U.flat_value _ _ z.prop
  rw [← (U.tag_inj S x).hasSum_iff o,eq]
  exact (hasSum_subtype_iff_of_support_subset (s := B.W S x)
    (fun z a => by_contra fun n => a (off _ _ n))).mpr (p.total x)

theorem flat_bound (x y : X) :
    1 - p.defect x y / 2 ≤ overlap (U.flat p S x) (U.flat p S y) := by
  let v (a : X) := min (p.p x a) (p.p y a)
  have o : Function.support v ⊆ B.W S x := by
    intro z h
    by_contra n
    exact h (by unfold v; rw [off _ _ n,min_eq_left (p.pos y z)])
  have h : HasSum (fun a : ↥(B.W S x) => v a.val) (overlap (p.p x) (p.p y)) :=
    (hasSum_subtype_iff_of_support_subset o).mpr (min_sum (p.pos x) (p.pos y) (p.total x))
  have t := min_sum (U.flat_nonneg p S x) (U.flat_nonneg p S y) (U.flat_total p off x)
  rw [← original p x y]
  refine h.tsum_eq.symm.le.trans (Summable.tsum_le_tsum_of_inj _ (U.tag_inj S x)
    (fun c _ => le_min (U.flat_nonneg _ _ _ _) (U.flat_nonneg _ _ _ _)) ?_
    h.summable t.summable)
  intro z
  unfold v tag
  rw [U.flat_value _ S z.prop]
  apply min_le_min le_rfl
  by_cases g : z.val ∈ B.W S y
  · exact (U.flat_value _ S g).symm.le
  rw [off _ _ g]
  exact U.flat_nonneg _ _ _ _

end Palette
end RandomFinitePartitions.Coupling
