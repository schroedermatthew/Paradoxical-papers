import RandomFinitePartitions.Printed
import RandomFinitePartitions.Illustrations
import RandomFinitePartitions.MetricBounds
import RandomFinitePartitions.Parameters
import RandomFinitePartitions.Quantitative
import RandomFinitePartitions.PartMinimum
import RandomFinitePartitions.ExampleFive
import RandomFinitePartitions.Sampling

/-! # Boundary examples and axiom inventory -/

open OccasionalBounds Set Filter MeasureTheory
noncomputable section
namespace RandomFinitePartitions.Audit

def balls : Geometry (⊤ : Setoid Unit) where
  W _ _ := Set.univ
  finite _ _ := Set.toFinite _
  borel _ := measurable_const
  sub _ _ _ _ := trivial
  large _ _ _ := Eventually.of_forall (fun _ => trivial)
  self _ _ := trivial
  zero _ _ _ := Subsingleton.elim _ _
  symm _ := trivial
  mono _ _ := trivial
  triangle _ _ := trivial

theorem singleton_sampling : ParametricSampling balls := by
  intro a p _ _ _ η e
  let b : Source := { Ω := Unit, μ := Measure.dirac () }
  let J : Random (⊤ : Setoid Unit) (a.Ω × b.Ω) :=
    { part := fun _ => OccasionalBounds.discrete Unit
      sub := fun _ _ _ _ => trivial
      test := (OccasionalBounds.discrete Unit).test.comp measurable_snd }
  refine ⟨b,J,?_⟩
  intro ω x y _
  have h : {t | (ω,t) ∈ J.cut x y} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ no => no (Subsingleton.elim x y))
  rw [h,measureReal_empty]
  have := (p ω).defect_nonneg x y
  unfold phi
  positivity

theorem singleton_criterion : JoinedStages (⊤ : Setoid Unit) ↔ OneBound balls :=
  (theoremC balls singleton_sampling).1.trans (theoremC balls singleton_sampling).2

theorem strict_fails : ¬ ∀ t : ℝ, 0 ≤ t → phi t < t := by
  intro h
  have := h 0 le_rfl
  norm_num [phi] at this

#print axioms agreement
#print axioms lemma1_of_races
#print axioms theoremA
#print axioms fair_branch
#print axioms harmonic_warning
#print axioms origin_fiber
#print axioms adjacent_copies
#print axioms edge_tolerance
#print axioms alongTower
#print axioms theoremA_31
#print axioms Results.uniformGeometry
#print axioms Results.chooseGeometry
#print axioms Results.propertyInf
#print axioms Results.uniformInf
#print axioms proposition4
#print axioms theoremC
#print axioms theoremC_12
#print axioms theoremC_23

#print axioms Results.family
#print axioms Results.increasing_envelopes
#print axioms Results.theoremA
#print axioms Adjacency.Graph.theoremA
#print axioms Results.theoremB
#print axioms Results.corollary2
#print axioms Results.proposition3
#print axioms Results.proposition4
#print axioms Results.theoremC
#print axioms Results.on_edges
#print axioms Results.metric_independence
#print axioms Results.uniform_waiting
#print axioms Fixed.row_minimum
#print axioms Fixed.part_minimum
#print axioms Example.example5
#print axioms Example.nonamenable
#print axioms Printed.lemma1
#print axioms Printed.theoremB
#print axioms Printed.corollary2
#print axioms Printed.propertyAtRadius
#print axioms Printed.proposition3
#print axioms Printed.proposition4
#print axioms Printed.theoremC
#print axioms Printed.example5

end RandomFinitePartitions.Audit
