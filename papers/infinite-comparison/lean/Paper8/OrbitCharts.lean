import Paper8.OrbitChartsSheets
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! §7.2. The quotient with constant finite orbit size is an open
finite covering, with a compact metrizable base. Continuous sums
along the sheets can take values in any topological additive monoid. -/

open Finset Topology
open scoped Classical
namespace Paper8

variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {ρ : X → Y} {b : ℕ}

theorem continuous_fiber_sum (hc : Continuous ρ) (ho : IsOpenMap ρ)
    (hs : Function.Surjective ρ) (fib : Y → Finset X)
    (mem : ∀ y x, x ∈ fib y ↔ ρ x = y) (card : ∀ y, (fib y).card = b)
    {E : Type} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (f : C(X,E)) :
    Continuous fun y : Y => ∑ x ∈ fib y, f x := by
  have q : IsOpenQuotientMap ρ := ⟨hs,hc,ho⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨U,hu,sep⟩ := (fib y).finite_toSet.t2_separation
  obtain ⟨V,hv,hy,e,he,_,_⟩ := OrbitCharts.sheets q.isOpenMap fib mem card y U hu sep
  have h : ContinuousOn (fun z : Y => ∑ x ∈ fib z, f x) V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : V.domRestrict (fun z => ∑ x ∈ fib z, f x) =
        fun z : V => ∑ i : fib y, f (e z i).val := by
      funext z
      change (∑ x ∈ fib z.val, f x) = _
      rw [Equiv.sum_comp (e z) (fun x => f x.val),Finset.univ_eq_attach,Finset.sum_attach]
    rw [eq]
    exact continuous_finsetSum _ (fun i _ => f.continuous.comp (he i))
  exact (h y hy).continuousAt (hv.mem_nhds hy)

namespace OrbitCharts

/-- Separate the whole fiber over the first point from one lift of
the second. Every point over the common open image must lie in
one of the prescribed sheets, by the bijection in `sheets`. -/
theorem hausdorff (ho : IsOpenMap ρ) (hs : Function.Surjective ρ)
    (fib : Y → Finset X) (mem : ∀ y x, x ∈ fib y ↔ ρ x = y)
    (card : ∀ y, (fib y).card = b) : T2Space Y := by
  constructor
  intro y z ne
  obtain ⟨x,rfl⟩ := hs z
  obtain ⟨U,hu,sep⟩ := ((fib y).finite_toSet.insert x).t2_separation
  have dis : (fib y : Set X).PairwiseDisjoint U :=
    fun _ ha _ hb ne => sep (Set.mem_insert_of_mem x ha) (Set.mem_insert_of_mem x hb) ne
  obtain ⟨V,hv,hy,e,_,he,_⟩ := sheets ho fib mem card y U hu dis
  refine ⟨V,ρ '' U x,hv,ho _ (hu x).2,hy,⟨x,(hu x).1,rfl⟩,Set.disjoint_left.mpr ?_⟩
  rintro _ hz ⟨w,hw,rfl⟩
  let t : V := ⟨ρ w,hz⟩
  obtain ⟨i,hi⟩ := (e t).surjective ⟨w,(mem t.val w).mpr rfl⟩
  have hix : i.val ≠ x := by
    intro h
    exact ne (((mem _ _).mp i.property).symm.trans (congrArg ρ h))
  have h := sep (Set.mem_insert_of_mem x i.property) (Set.mem_insert _ _) hix
  exact Set.disjoint_left.mp h (he t i) (by rw [hi]; exact hw)

theorem local_homeomorph (hc : Continuous ρ) (ho : IsOpenMap ρ)
    (fib : Y → Finset X) (mem : ∀ y x, x ∈ fib y ↔ ρ x = y)
    (card : ∀ y, (fib y).card = b) : IsLocalHomeomorph ρ := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,hu,sep⟩ := (fib (ρ x)).finite_toSet.t2_separation
  obtain ⟨V,hv,hy,e,_,_,uniq⟩ := sheets ho fib mem card _ U hu sep
  let W := U x ∩ ρ ⁻¹' V
  have hw : IsOpen W := (hu x).2.inter (hv.preimage hc)
  have inj : W.InjOn ρ := by
    intro u h v k eq
    let i : fib (ρ x) := ⟨x,(mem _ _).mpr rfl⟩
    let z : V := ⟨ρ u,h.2⟩
    exact (uniq z i u h.1 rfl).symm.trans (uniq z i v k.1 eq.symm)
  refine ⟨W,hw.mem_nhds ⟨(hu x).1,hy⟩,?_⟩
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.comp continuous_subtypeVal)
    (Set.injOn_iff_injective.mp inj) (ho.comp hw.isOpenMap_subtypeVal)

end OrbitCharts

/-- For an orbit projection, constant finite orbit size suffices.
The acting subgroup itself may be infinite. -/
theorem orbit_charts [CompactSpace X] (hc : Continuous ρ) (ho : IsOpenMap ρ)
    (hs : Function.Surjective ρ) (fib : Y → Finset X)
    (mem : ∀ y x, x ∈ fib y ↔ ρ x = y) (card : ∀ y, (fib y).card = b) :
    CompactSpace Y ∧ T2Space Y ∧ SecondCountableTopology Y ∧
      TopologicalSpace.MetrizableSpace Y ∧ IsCoveringMap ρ := by
  have q : IsOpenQuotientMap ρ := ⟨hs,hc,ho⟩
  let : CompactSpace Y := hs.compactSpace hc
  let : T2Space Y := OrbitCharts.hausdorff ho hs fib mem card
  let : SecondCountableTopology Y := q.secondCountableTopology
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,
    isLocalHomeomorph_iff_isCoveringMap.mp (OrbitCharts.local_homeomorph hc ho fib mem card)⟩

end Paper8
