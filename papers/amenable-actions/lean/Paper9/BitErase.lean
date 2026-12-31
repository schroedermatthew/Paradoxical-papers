import Paper9.BitAction

/-! §9.6. Erasing the visible entries of a clopen mask. The
implementing group element is chosen out of a single finite palette. -/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}
  (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)

namespace Mask
variable (m : Mask U)

def cut (y : Y) (z : I → ZMod 2) (i : I) := if i ∈ m.val y then 0 else z i

def erase : Space U → Space U :=
  Quotient.lift (fun p => Bits.mk U (p.1,m.cut p.1 p.2)) (by
    rintro ⟨y,z⟩ ⟨y',z'⟩ ⟨e,h⟩
    change y = y' at e
    subst y'
    apply mk_eq.mpr
    refine ⟨rfl,fun i hi => ?_⟩
    exact congrArg (fun a => if i ∈ m.val y then 0 else a) (h i hi))

lemma erase_mk (y z) : m.erase (Bits.mk U (y,z)) = Bits.mk U (y,m.cut y z) := rfl

theorem erase_cont : Continuous m.erase := by
  rw [(isQuotientMap_mk U).continuous_iff]
  have c : Continuous (fun p : Y × (I → ZMod 2) => m.cut p.1 p.2) := by
    apply continuous_pi
    intro i
    rw [continuous_iff_continuousAt]
    intro p
    have ci : Continuous (fun q : Y × (I → ZMod 2) =>
        if i ∈ m.val p.1 then (0 : ZMod 2) else q.2 i) := by
      by_cases h : i ∈ m.val p.1
      · simp only [ite_eq_left h]
        exact continuous_const
      simp only [ite_eq_right h]
      exact (continuous_apply i).comp continuous_snd
    apply ci.continuousAt.congr
    filter_upwards [continuous_fst.continuousAt.eventually (m.lc.eventually_eq p.1)] with q e
    simp only [cut,e]
  exact (isQuotientMap_mk U).continuous.comp (continuous_fst.prodMk c)

variable [CompactSpace Y]

theorem indices : ∃ S : Finset I, ∀ y, m.val y ⊆ S := by
  let S := m.lc.range_finite.toFinset
  exact ⟨S.biUnion id,fun y i hi =>
    Finset.mem_biUnion.mpr ⟨_,m.lc.range_finite.mem_toFinset.mpr (mem_range_self y),hi⟩⟩

def adjust (z : I → ZMod 2) : K hU where
  move := 1
  lamp y i := if i ∈ m.val y then z i else 0
  lc := m.lc.comp (fun s i => if i ∈ s then z i else 0)
  fin := by
    obtain ⟨S,h⟩ := m.indices
    apply S.finite_toSet.subset
    rintro i ⟨y,a⟩
    exact h y (by by_contra e; exact a (ite_eq_right e))
  sub y i h := m.sub y i (by by_contra e; exact h (ite_eq_right e))
  
lemma adjust_mk (y) (z d : I → ZMod 2) :
    m.adjust hU d • Bits.mk U (y,z) =
    Bits.mk U (y,fun i => (if i ∈ m.val y then d i else 0) + z i) := by
  rw [smul_mk]
  apply mk_eq.mpr
  simp [swap,adjust]

theorem bounded : Embed.Bounded (K hU) m.erase := by
  obtain ⟨S,h⟩ := m.indices
  let ext (a : S → ZMod 2) (i : I) := if e : i ∈ S then -a ⟨i,e⟩ else 0
  let A := fun a => m.adjust hU (ext a)
  refine ⟨Finset.univ.image A,?_⟩
  intro x
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  let a := fun i : S => z i.val
  refine ⟨A a,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  unfold A
  rw [adjust_mk,erase_mk]
  refine mk_eq.mpr ⟨rfl,fun i _ => ?_⟩
  by_cases v : i ∈ m.val y
  · simp [cut,v,ext,h _ v,a]
  simp [cut,v]

end Mask
end Paper9.Bits
