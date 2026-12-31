import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Paper 7, §13.3. The topology and measurable space on three copies

The chart uses two left copies and a right copy. Product rectangles and
images of clopen sets in either summand form the required clopen bases.
The sum measurable structure agrees with the Borel structure, so no
change of measurable space is needed when restricting the matching.
-/

open Set Topology
namespace Paper7.Sparse

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

theorem zero_prod [ZeroDimensionalSpace U] [ZeroDimensionalSpace V] :
    ZeroDimensionalSpace (U × V) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (isTopologicalBasis_isClopen.prod isTopologicalBasis_isClopen)
  rintro _ ⟨s,hs,t,ht,rfl⟩
  exact IsClopen.prod hs ht

theorem zero_sum [ZeroDimensionalSpace U] [ZeroDimensionalSpace V] :
    ZeroDimensionalSpace (U ⊕ V) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (isTopologicalBasis_isClopen.sum isTopologicalBasis_isClopen)
  rintro _ (⟨s,hs,rfl⟩ | ⟨t,ht,rfl⟩)
  · exact ⟨isClosedMap_inl _ (IsClopen.isClosed hs),isOpenMap_inl _ (IsClopen.isOpen hs)⟩
  · exact ⟨isClosedMap_inr _ (IsClopen.isClosed ht),isOpenMap_inr _ (IsClopen.isOpen ht)⟩

scoped instance tagged_zero [ZeroDimensionalSpace V] :
    ZeroDimensionalSpace ((Bool × V) ⊕ V) := by
  let : ZeroDimensionalSpace (Bool × V) := zero_prod
  exact zero_sum

variable [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

theorem borel_sum : BorelSpace (U ⊕ V) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro A h
    obtain ⟨hl,hr⟩ := measurableSet_sum_iff.mp h
    let : MeasurableSpace (U ⊕ V) := borel _
    have : BorelSpace (U ⊕ V) := ⟨rfl⟩
    have e : A = (Sum.inl '' (Sum.inl ⁻¹' A)) ∪ (Sum.inr '' (Sum.inr ⁻¹' A)) := by
      ext (x | y) <;> simp
    rw [e]
    exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' hl).union
      (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' hr)
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    obtain ⟨hl,hr⟩ := isOpen_sum_iff.mp hA
    exact measurableSet_sum_iff.mpr ⟨hl.measurableSet,hr.measurableSet⟩

scoped instance tagged_borel [SecondCountableTopology V] : BorelSpace ((Bool × V) ⊕ V) :=
  borel_sum

end Paper7.Sparse
