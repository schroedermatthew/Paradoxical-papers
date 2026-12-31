import SparseErrors.FinalAudit
import SparseErrors.Packing
import SparseErrors.Alternative
import SparseErrors.Slice
import SparseErrors.Ultralimit
import SparseErrors.Samples
import SparseErrors.Invariant

/-! # Remaining sections. Dependencies and checks of limiting cases -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


#print axioms interval_sample
#print axioms Tiles.step
#print axioms Tiles.stages
#print axioms relative
#print axioms InvariantOn.partial
#print axioms Charge.estimate
#print axioms Charge.vanish
#print axioms Paper9.theoremA
#print axioms corollary4
#print axioms simultaneous_packing
#print axioms Axis.dyadic
#print axioms Axis.level
#print axioms Axis.example5
#print axioms Axis.box_folner
#print axioms Axis.no_agreement
#print axioms Axis.example_charge
#print axioms Vertical.slice
#print axioms Vertical.copy
#print axioms Vertical.slice_density
#print axioms Vertical.no_probability

namespace Vertical

omit [MeasurableSpace X] in
/-- The vertical translation example of §4.2, with trivial horizontal group. -/
theorem singleton [Subsingleton G] (x y : X) :
    (y,(0:ℤ)) ∈ MulAction.orbit (GroupOf G) (x,0) ↔ x = y := by
  rw [copy]
  constructor
  · rintro ⟨g,h⟩
    rw [Subsingleton.elim g 1] at h
    exact (one_smul G x).symm.trans h
  rintro rfl
  exact ⟨1,one_smul G x⟩

end Vertical

#check simultaneous_packing Audit.one_folner (fun _ => (Set.univ : Set Unit)) rfl
  (fun _ => MeasurableSet.univ)

example : ∃ i m, BorelTransfer (Axis.moves (2^i))
    (Axis.region true ∩ errors Axis.same {Multiplicative.ofAdd ((0:ℤ),-1)})
    (Axis.region true) 7 m := Axis.example5 _ true 7 (by decide)

end SparseErrors
