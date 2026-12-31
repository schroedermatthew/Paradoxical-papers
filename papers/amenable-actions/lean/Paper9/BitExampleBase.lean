import Paper9.BitProposition
import Paper9.DimFinish
import Paper9.OrbitGCondition

/-! §9.6. The locally virtually polycyclic case and the generic
nowhere-dense positive-measure set for minimal Cantor systems. -/

open Set TopologicalSpace MeasureTheory Filter Topology
noncomputable section
namespace Paper9
open Bits Embed

theorem proposition34_local' {I Y H : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [PerfectSpace Y] [TotallyDisconnectedSpace Y] [Group H] [MulAction H Y] [MulAction H I]
    [ContinuousConstSMul H Y] [Countable H] [Countable I] {U : I → Set Y}
    (p : LocallyVirtuallyPolycyclic H) (hm : MulAction.IsMinimal H Y) (free : Free H Y)
    (op : ∀ i, IsOpen (U i)) (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i) :
    MulAction.IsMinimal (Gamma hU) (Space U) ∧
    SingleHomeomorphism (Orbit (Gamma hU) (X := Space U)) :=
  proposition34_local theorem22 p hm free op hU

namespace Bits
variable {G Y : Type} [Group G] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [PerfectSpace Y] [MulAction G Y]

omit [CompactSpace Y] [Nonempty Y] in
theorem orbit_infinite (hm : MulAction.IsMinimal G Y) (x : Y) :
    (MulAction.orbit G x).Infinite := by
  intro f
  have all : MulAction.orbit G x = univ := eq_univ_of_forall fun z =>
    f.isClosed.closure_subset ((hm.dense_orbit x) z)
  rw [all] at f
  exact infinite_of_mem_nhds x univ_mem f

omit [CompactSpace Y] [Nonempty Y] in
theorem cyclic_free [IsCyclic G] (hm : MulAction.IsMinimal G Y) : Free G Y := by
  apply Free.of_fixed
  intro g x e
  let S := MulAction.stabilizer G x
  have : Infinite (MulAction.orbit G x) := (orbit_infinite hm x).to_subtype
  have : Infinite (G ⧸ S) :=
    Infinite.of_injective (MulAction.orbitEquivQuotientStabilizer G x)
      (MulAction.orbitEquivQuotientStabilizer G x).injective
  obtain ⟨t,h⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have powers (u : G) : ∃ n : ℤ, t ^ n = u :=
    Subgroup.mem_zpowers_iff.mp (by rw [h]; trivial)
  let π := QuotientGroup.mk' S
  have nz : ¬IsOfFinOrder (π t) := by
    have ord : orderOf (π t) = 0 := Infinite.orderOf_eq_zero_of_forall_mem_zpowers fun q => by
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective S q
      obtain ⟨n,rfl⟩ := powers u
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,(map_zpow π _ _).symm⟩
    exact fun a => (orderOf_pos_iff.mpr a).ne' ord
  obtain ⟨n,rfl⟩ := powers g
  have ne : n = 0 := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr nz
    dsimp only
    rw [zpow_zero,← map_zpow]
    exact (QuotientGroup.eq_one_iff _).mpr e
  rw [ne,zpow_zero]

omit [Nonempty Y] in
theorem dense_small [MeasurableSpace Y] [BorelSpace Y] (hm : MulAction.IsMinimal G Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] [SMulInvariantMeasure G Y ν] :
    ∃ D : Set Y, IsOpen D ∧ Dense D ∧ ν Dᶜ ≠ 0 := by
  have : NullSingletonClass ν := by
    constructor
    intro y
    by_contra nz
    apply orbit_infinite hm y
    refine OrbitG.finite_incidence (μ := ν) (A := fun z => {z}) nz
      (fun _ => measurableSet_singleton _) ?_
      (Eventually.of_forall fun z => (finite_singleton z).subset fun _ h => Eq.symm h)
    rintro _ ⟨g,rfl⟩
    rw [← measure_preimage_smul ν g]
    congr 1
    ext u
    exact (MulAction.injective g).eq_iff
  obtain ⟨s,c,d⟩ := exists_countable_dense Y
  obtain ⟨D,h,o,k⟩ := s.exists_isOpen_lt_of_lt (μ := ν) 1
    (by rw [c.measure_zero]; exact zero_lt_one)
  refine ⟨D,o,d.mono h,?_⟩
  rw [measure_compl o.measurableSet (measure_ne_top _ _),measure_univ]
  exact (tsub_pos_iff_lt.mpr k).ne'

end Bits
end Paper9
