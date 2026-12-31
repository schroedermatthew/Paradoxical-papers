import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Separation.Regular
import Paper11.Charge

/-!
# Paper 11: from a charge to a Borel measure (Sections 2.2 and 6.3)

On a compact Hausdorff space with a countable clopen basis every nonnegative charge extends to exactly one Borel measure. A continuous map that respects
the charges respects the measures.
-/

namespace Paper11

open Set Function MeasureTheory Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isSetRing_clopen (X : Type*) [TopologicalSpace X] : IsSetRing {U : Set X | IsClopen U} where
  empty_mem := isClopen_empty
  union_mem _ _ hU hV := IsClopen.union hU hV
  sdiff_mem _ _ hU hV := IsClopen.diff hU hV

/-- The clopen sets generate the Borel sets. -/
theorem borel_eq_clopen [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    ‹MeasurableSpace X› = MeasurableSpace.generateFrom {U : Set X | IsClopen U} := by
  rw [BorelSpace.measurable_eq (α := X)]
  exact (isTopologicalBasis_isClopen (X := X)).borel_eq_generateFrom

/-- Two finite Borel measures with the same values on clopen sets are equal. -/
theorem measure_ext_clopen [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] (h : ∀ U, IsClopen U → μ U = ν U) : μ = ν :=
  ext_of_generate_finite _ borel_eq_clopen (fun _ hU _ hV _ => IsClopen.inter hU hV) h (h univ isClopen_univ)

/-- **Every nonnegative charge extends to a Borel measure.** -/
theorem exists_measure [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (κ : Charge X ℝ) (h0 : ∀ U, IsClopen U → 0 ≤ κ U) : ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ U, IsClopen U → μ U = ENNReal.ofReal (κ U) := by
  let m : AddContent ENNReal {U : Set X | IsClopen U} := IsSetRing.addContent_of_union (fun U => ENNReal.ofReal (κ U)) (isSetRing_clopen X)
    (by simp [κ.empty]) (fun {U V} hU hV h => by
      rw [κ.union hU hV h, ENNReal.ofReal_add (h0 U hU) (h0 V hV)])
  have hm : ∀ U, m U = ENNReal.ofReal (κ U) := fun U => rfl
  have hr := isSetRing_clopen X
  -- countable covers of clopen sets have finite subcovers
  have hσ : m.IsSigmaSubadditive := by
    intro f hf hU
    obtain ⟨t, ht⟩ := (IsClopen.isClosed hU).isCompact.elim_finite_subcover f (fun i => IsClopen.isOpen (hf i)) subset_rfl
    have h1 : (⋃ i, f i) = ⋃ i ∈ t, f i := subset_antisymm ht (iUnion₂_subset fun i _ => subset_iUnion f i)
    rw [h1]
    exact (addContent_biUnion_le hr fun i _ => hf i).trans (sum_le_tsum t)
  refine ⟨m.measure hr.isSetSemiring borel_eq_clopen.le hσ, ⟨?_⟩, fun U hU => ?_⟩
  · rw [AddContent.measure_eq m hr.isSetSemiring borel_eq_clopen hσ (show univ ∈ {U : Set X | IsClopen U} from isClopen_univ), hm]
    exact ENNReal.ofReal_lt_top
  · rw [AddContent.measure_eq m hr.isSetSemiring borel_eq_clopen hσ hU, hm]

/-- A continuous map that respects two charges respects their measures. -/
theorem map_eq_of_clopen [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] {f : X → Y} (hf : Continuous f)
    (h : ∀ U, IsClopen U → μ (f ⁻¹' U) = ν U) : μ.map f = ν := by
  have : IsFiniteMeasure (μ.map f) := inferInstance
  refine measure_ext_clopen fun U hU => ?_
  rw [Measure.map_apply hf.measurable hU.2.measurableSet, h U hU]

end Paper11
