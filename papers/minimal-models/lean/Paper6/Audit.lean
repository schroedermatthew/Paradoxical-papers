import Paper6.BoardFactors
import Paper6.BoardFinite
import Paper6.FlowSimple
import Paper6.RepairBound
import Paper6.Restriction
import Paper6.Consequences
import Paper6.Main
import Paper6.MarkedModels
import Paper6.Background
import Paper6.FlowEquations
import Paper6.FlowReserved
import Paper6.Base
import Paper6.BaseExamples
import Paper6.Arrays
import Paper6.Isomorphism
import Paper6.Models
import Paper6.MinimalImage
import Paper6.CaseII
import Paper6.FlowInsertion
import Paper6.FlowPatch
import Paper6.FlowResidual
import Paper6.FlowTest
import Paper6.FlowSeed
import Paper6.FlowSimultaneous
import Paper6.FlowGeometry
import Paper6.MarkLimit
import Paper6.MarkNetwork
import Paper6.MarkIncidence

/-! # Examples and axiom reports for Paper 6
The row example tests the gluing construction with two genuinely distinct
choices at every index. The arithmetic examples include infinity. -/

namespace Paper6.Audit

def allowed (_ : Unit) (_ : ℕ+) (_ : Bool) : Prop := True

theorem available : ∀ a k, ∃ v, allowed a k v := fun _ _ => ⟨false,trivial⟩

example : (Array.diagram allowed available).CanSplice :=
  Array.canSplice allowed available

example : (Array.diagram allowed available).VariableRows :=
  Array.variableRows allowed available () fun _ => ⟨false,true,trivial,trivial,by decide⟩

example : rowGcd ∅ = 0 := rowGcd_empty
example : rowGcd {6,10} = 2 := Examples.six_ten
example : rowGcd {1} = 1 := rowGcd_singleton _
example : prepend 3 1 (fun _ => false) 1 = true := by decide
example : prepend 3 1 (fun _ => true) 3 = true := by decide

example : 5 ≤ (((Finset.univ : Finset (Fin 7)).erase 0) ∩
    (Finset.univ.erase 6)).card :=
  Ray.overlap (h := 1) rfl _ _ (by decide) (by decide)

/-- The free group gives a nonvacuous instance of the entire base construction. -/
example : ∃ (B : Type) (_ : TopologicalSpace B) (_ : Paper1.IsCantor B)
    (_ : MulAction (FreeGroup Bool) B) (_ : ContinuousConstSMul (FreeGroup Bool) B),
    Paper1.IsFreeAction (FreeGroup Bool) B ∧ MulAction.IsMinimal (FreeGroup Bool) B ∧
    Paper5.period (FreeGroup Bool) B = 0 ∧ Base.Preserves (FreeGroup Bool) B := by
  have h := Paper5.nonamenable_of_free (MonoidHom.id (FreeGroup Bool)) Function.injective_id
  obtain ⟨_,_,_,_,_,_,_,_,X,_,_,_,_,_,_,_,hc,hf,hm,_,_,_,hp,pr,_⟩ := Base.base h
  exact ⟨X,inferInstance,hc,inferInstance,inferInstance,hf,hm,hp,pr⟩


/-- The free group realizes both existence statements, with no hypotheses
about the markers, the Borel isomorphisms or the periods. -/
example : FamilyModels (FreeGroup Bool) ∧ Simultaneous (FreeGroup Bool) :=
  Paper6.models (Paper5.nonamenable_of_free (MonoidHom.id _) Function.injective_id)

example : ∀ k, Board.ix (Board.pos k) = k := Board.ix_pos
example : ∀ k, Board.pos (Board.ix k) = k := Board.pos_ix

end Paper6.Audit

open Paper6
#print axioms Paper6.Base.base
#print axioms Paper6.Base.minimal_base
#print axioms Paper6.Base.equation1_projected
#print axioms Paper6.Base.equation2
#print axioms Paper6.Base.equation3_4
#print axioms Paper6.Base.equation5
#print axioms Paper6.Base.equation6
#print axioms Paper6.Base.equation7
#print axioms Paper6.Base.equation8
#print axioms Paper6.Flow.Graph.graphs
#print axioms Paper6.Flow.equation10
#print axioms Paper6.Flow.equation11_I
#print axioms Paper6.Flow.equation11_II
#print axioms Paper6.lemma1a
#print axioms Paper6.lemma1b
#print axioms Paper6.outer13
#print axioms Paper6.protected14
#print axioms Paper6.protected14_limit
#print axioms Paper6.shape15
#print axioms Paper6.forces16
#print axioms Paper6.marks17
#print axioms Paper6.mark_limit
#print axioms Paper6.MarkStages.mark_open_dense
#print axioms Paper6.Flow.fill_example
#print axioms Paper6.Flow.Graph.Prescription.equation18
#print axioms Paper6.Flow.Graph.Prescription.arbitrary_bits
#print axioms Paper6.Array.canSplice
#print axioms Paper6.Array.variableRows
#print axioms Paper6.borel_over
#print axioms Paper6.isomorphism_of_codes
#print axioms Paper6.uniqueHomeo
#print axioms Paper6.Diagram.map_iff
#print axioms Paper6.Diagram.map_unique
#print axioms Paper6.Diagram.drop_equivariant
#print axioms Paper6.Diagram.fiberHomeo
#print axioms Paper6.finite_gcd
#print axioms Paper6.Diagram.finite_equation
#print axioms Paper6.Diagram.period_of_finite_tests
#print axioms Paper6.finite_test_of_stages
#print axioms Paper6.Flow.Network.retract
#print axioms Paper6.Flow.Network.equation21
#print axioms Paper6.Flow.Network.equation22
#print axioms Paper6.Flow.Network.equation23
#print axioms Paper6.Flow.Tentative.one_insertion
#print axioms Paper6.Flow.Network.Dist.simultaneous
#print axioms Paper6.Diagram.equation19_I
#print axioms Paper5.lemma7
#print axioms Paper6.Ray.retained
#print axioms Paper6.Lift.Selection.hyp
#print axioms Paper6.Lift.Residual.end_balance
#print axioms Paper6.Ray.equation25
#print axioms Paper6.Ray.constant_on_base
#print axioms Paper6.Ray.layer_sum
#print axioms Paper6.Lift.Residual.equation19_II
#print axioms Paper6.theoremA_of_models
#print axioms Paper6.Diagram.simultaneous_of_rows
#print axioms Paper6.Examples.continuum
#print axioms Paper6.Examples.fiber_counts
#print axioms Paper6.Examples.incomparable
#print axioms Paper6.minimal_image
#print axioms Paper6.Lift.Residual.background
#print axioms Paper6.Lift.Residual.filled
#print axioms Paper6.Diagram.theoremB_of_diagram
#print axioms Paper6.MarkStages.models
#print axioms Paper6.outside
#print axioms Paper6.common_exterior
#print axioms Paper6.MarkStages.common_locus
#print axioms Paper6.theoremA
#print axioms Paper6.theoremB
#print axioms Paper6.models
#print axioms Paper6.Repair.Data.caseI
#print axioms Paper6.Lift.caseII
#print axioms Paper6.Board.build_extra
#print axioms Paper6.Board.Limit.singleton
#print axioms Paper6.Board.Limit.iso
#print axioms Paper6.Board.Chosen.empty_period
#print axioms Paper6.Board.finite_bound
#print axioms Paper6.Board.Limit.splice
#print axioms Paper6.Board.Filler.limit
#print axioms Paper6.Repair.Data.extra
#print axioms Paper6.Repair.Data.test19
#print axioms Paper6.Lift.testII
#print axioms Paper6.Base.finite_observations_zero
#print axioms Paper6.Base.relative_cylinders
#print axioms Paper6.Base.closed_extension
#print axioms Paper6.Base.project_fst
#print axioms Paper6.Base.returns_half
#print axioms Paper6.Examples.three_from_two
#print axioms Paper6.Examples.diamond
#print axioms Paper6.Examples.full_neighborhood
#print axioms Paper6.Examples.continuous_at_lift
#print axioms Paper6.Lift.forward_ray
#print axioms Paper6.Lift.ends_iff
#print axioms Paper6.Lift.bitHomeo
#print axioms Paper6.Board.stage_description
#print axioms Paper6.Board.no_subgroup_probability
#print axioms Paper6.Board.Limit.label_pair
#print axioms Paper6.Board.Limit.independent_labels
#print axioms Paper6.Examples.restriction_example
#print axioms Paper6.Flow.Network.simple_transfer
#print axioms Paper6.Repair.Data.common_bound
