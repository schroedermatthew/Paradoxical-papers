import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Perfect
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.ZMod

/-! §9.6. At a base point only the bits on its active open sets
are visible. All other bits are forgotten by the quotient. -/
open Set Topology TopologicalSpace
namespace Paper9.Bits
variable {I Y : Type}

def related (U : I → Set Y) : Setoid (Y × (I → ZMod 2)) where
  r p q := p.1 = q.1 ∧ ∀ i, p.1 ∈ U i → p.2 i = q.2 i
  iseqv := by
    refine ⟨fun _ => ⟨rfl,fun _ _ => rfl⟩,?_,?_⟩
    · rintro p q ⟨e,a⟩
      exact ⟨e.symm,fun i h => (a i (e.symm ▸ h)).symm⟩
    rintro p q r ⟨e,a⟩ ⟨d,b⟩
    exact ⟨e.trans d,fun i h => (a i h).trans (b i (e ▸ h))⟩

abbrev Space (U : I → Set Y) := Quotient (related U)

def mk (U : I → Set Y) (p : Y × (I → ZMod 2)) : Space U := Quotient.mk _ p

lemma mk_eq {U : I → Set Y} {y y' : Y} {z z' : I → ZMod 2} :
    mk U (y,z) = mk U (y',z') ↔ y = y' ∧ ∀ i, y ∈ U i → z i = z' i :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := related U) h⟩

lemma mk_surjective (U : I → Set Y) : Function.Surjective (mk U) := Quotient.mk_surjective

def base {U : I → Set Y} : Space U → Y := Quotient.lift Prod.fst fun _ _ h => h.1

@[simp] lemma base_mk {U : I → Set Y} (p : Y × (I → ZMod 2)) :
    base (mk U p) = p.1 := rfl

variable [TopologicalSpace Y] (U : I → Set Y)

lemma isQuotientMap_mk : IsQuotientMap (mk U) := isQuotientMap_quotient_mk'

lemma base_continuous : Continuous (base (U := U)) :=
  (isQuotientMap_mk U).continuous_iff.mpr continuous_fst

lemma isOpenMap_base : IsOpenMap (base (U := U)) := by
  intro V h
  rw [← (mk_surjective U).image_preimage V,image_image]
  exact isOpenMap_fst _ (h.preimage (isQuotientMap_mk U).continuous)

lemma compact [CompactSpace Y] : CompactSpace (Space U) := by
  exact ⟨(mk_surjective U).range_eq ▸ isCompact_range (isQuotientMap_mk U).continuous⟩

omit [TopologicalSpace Y] in
lemma nonempty [Nonempty Y] : Nonempty (Space U) := ⟨mk _ (Classical.arbitrary _)⟩

lemma perfect [PerfectSpace Y] : PerfectSpace (Space U) := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro x
  by_contra h
  have z : IsOpen ({x} : Set (Space U)) := (isOpen_singleton_iff_punctured_nhds _).mpr
    (Filter.not_neBot.mp h)
  have v := isOpenMap_base U _ z
  rw [image_singleton] at v
  exact (Filter.not_neBot.mpr ((isOpen_singleton_iff_punctured_nhds _).mp v)) inferInstance

end Paper9.Bits
