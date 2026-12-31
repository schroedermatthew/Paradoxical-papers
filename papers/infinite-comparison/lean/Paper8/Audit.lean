import Paper8.NormalSamples
import Paper8.OrdinalSeries
import Paper8.PrintedConditions
import Paper8.LampLabels
import Paper8.ExampleRemarks
import Mathlib.SetTheory.Cardinal.Free
import Paper8.Consequences
import Paper8.FreeTowers
import Paper8.Polynomial
import Paper8.GreedyExamples
import Paper8.GrowthOpen
import Paper8.IndexApplications
import Paper8.FiniteClasses
import Paper8.MoveOff
import Paper8.FixedCoordinate
import Paper8.TheoremA
import Paper8.FiberTheorems
import Paper8.RankExampleStatements
import Paper8.SolenoidCubes
import Paper8.SolenoidFirst
import Paper8.ExampleRestriction
import Paper8.ExampleRegularSubgroup
import Paper8.ExampleFixedWords
import Paper8.FiberFiniteDimension
import Paper8.Folner
import Paper8.Covariant
import Paper8.ListOrder
import Paper8.OrbitRemoval
import Paper8.OrbitLiftProbability

/-! Axiom checks, a concrete nonamenable quotient, and the sharpness of
the two-tower example in §1.1. -/

namespace Paper8
open scoped Classical

#print axioms Covariant.isometry
#print axioms Covariant.pair
#print axioms Compares.one_le_measure
#print axioms NoInvariantProbability.infinite
#print axioms not_leftFolner_of_noInvariant
#print axioms folner_hall
#print axioms noInvariant_of_not_leftFolner
#print axioms TopologicallyAmenable.noInvariant_iff
#print axioms noInvariantProbability_of_comparison
#print axioms Towers.families
#print axioms proposition2a
#print axioms proposition2b
#print axioms towers_finiteIndex_iff
#print axioms mπ_attained
#print axioms expansion_of_not_leftFolner
#print axioms Towers.expansion
#print axioms remove_repetitions
#print axioms tower_comparison
#print axioms theoremC
#print axioms theoremA_finite
#print axioms lemma1
#print axioms lemma1_points
#print axioms Greedy.losses
#print axioms GreedyExamples.point_pieces
#print axioms GreedyExamples.move_test_fails
#print axioms GreedyExamples.weak_tests_fail
#print axioms subgroup_count
#print axioms theoremA_b
#print axioms local_kernel_count
#print axioms theoremA_local
#print axioms power_dichotomy
#print axioms growth_count
#print axioms growth_packing
#print axioms OrbitFinite.word_codes
#print axioms Effective.local_of_bounded_orbits
#print axioms unbounded_covers
#print axioms polynomial_covers
#print axioms theoremA_a
#print axioms polyKernel_iff_subgroupGrowth
#print axioms wordBall.change_generators
#print axioms degree_zero_iff
#print axioms TopologicallyAmenable.subgroup
#print axioms minimal_component
#print axioms NoInvariantProbability.component
#print axioms lift_component
#print axioms finiteIndex_comparison
#print axioms theoremA_a_index
#print axioms theoremA_b_index
#print axioms point_quotient_cover
#print axioms orbit_lt_closed
#print axioms orbit_lt_invariant
#print axioms normal_orbit_dichotomy
#print axioms finite_orbit_count
#print axioms finite_orbit_cover
#print axioms FiniteConjugation.of_finite_classes
#print axioms finite_neighborhood_disjoint
#print axioms FiniteMoves.cover
#print axioms lemma3
#print axioms lemma3_of_infinite_orbits
#print axioms comparison_of_finite_conjugation
#print axioms move_off
#print axioms move_off_hilbert
#print axioms Wreath.kernel
#print axioms Wreath.finiteConjugation
#print axioms theoremA_c
#print axioms theoremA_c_regular
#print axioms theoremA_c_index
#print axioms Wreath.all_shifts
#print axioms Wreath.finiteConjugation_all
#print axioms theoremA_c_all_orbits
#print axioms theoremA_c_all_orbits_index
#print axioms fixed_coordinate
#print axioms fixed_no_displacement
#print axioms FixedLamp.singleton_fails
#print axioms free_towers
#print axioms nilpotent_growth
#print axioms nilpotent_criterion
#print axioms Collect.uniform
#print axioms lemma3_over
#print axioms one_direction
#print axioms orbit_mod_multiples
#print axioms lemma4
#print axioms lemma4_over
#print axioms lemma5
#print axioms lemma5_conjugation
#print axioms proposition6
#print axioms proposition6_over
#print axioms TopologicallyAmenable.push
#print axioms Orbit.action
#print axioms Orbit.covering
#print axioms orbit_charts
#print axioms continuous_fiber_sum
#print axioms Orbit.avg_defect
#print axioms Orbit.amenable
#print axioms factor_minimal
#print axioms noInvariant_of_continuous_fiber_sums
#print axioms noInvariant_finite_factor
#print axioms lift_invariant_probability
#print axioms lift_comparison_one_fiber
#print axioms lift_comparison_finite
#print axioms Orbit.removal
#print axioms Layer.finite_quotient
#print axioms Layer.large_finite
#print axioms Series.limit
#print axioms theorem7_first
#print axioms theorem7_second
#print axioms Hypercentral.upper_top_iff
#print axioms Hypercentral.countable_height
#print axioms PruferBound.factor
#print axioms solvable_chain
#print axioms hypercentral_chain
#print axioms theoremA_d
#print axioms theoremA_d_index
#print axioms theoremA_e
#print axioms theoremA_e_index
#print axioms theoremA
#print axioms theoremA_index
#print axioms Jordan.kernel_example
#print axioms Jordan.exact_class
#print axioms Jordan.onto_surjective
#print axioms Jordan.failure_of_growth
#print axioms theoremB_1
#print axioms theoremB_2
#print axioms theoremB_3
#print axioms theoremB
#print axioms theoremB_finite_dimensional_fiber
#print axioms StabilizerBound.of_local
#print axioms StabilizerBound.of_growth
#print axioms Fiber.dimLE_iff
#print axioms lemma8
#print axioms Fiber.clopen_comparison
#print axioms Fiber.PacksOn.select
#print axioms Fiber.PacksOn.reduce
#print axioms Fiber.minimal_comparison
#print axioms corollary9
#print axioms Fiber.DimLE.return_cover
#print axioms Fiber.CountableDim.finite
#print axioms Fiber.countableDim_iff_finite
#print axioms Ends.boundary
#print axioms Ends.fixed_ncard
#print axioms Ends.two_fixed
#print axioms Ends.fixed_words_ncard
#print axioms Ends.boundary_equivariant
#print axioms Ends.word_action_rule
#print axioms Plane.freeEquiv
#print axioms Rotate.arc_formula
#print axioms Plane.regular_example
#print axioms finite_amenable_normal
#print axioms Plane.every_quotient
#print axioms Plane.regular_not_subgroup
#print axioms Dyadic.first_example
#print axioms Dyadic.second_example
#print axioms Solenoid.first_properties
#print axioms Solenoid.second_properties
#print axioms Solenoid.pi_parameters
#print axioms Solenoid.torus_dense
#print axioms Solenoid.dense_product
#print axioms Solenoid.first_cubes
#print axioms Solenoid.second_cubes
#print axioms circle_cubes
#print axioms Plane.proposition10
#print axioms Plane.restricted_action
#print axioms Plane.restricted_label
#print axioms Plane.multiplicity_one

/-- With one tower the covering condition forces its base to be the
whole group. Two distinct levels then intersect. -/
theorem no_single_tower (Q : Type) [Group Q] [Nontrivial Q] : ¬ Towers Q 1 := by
  obtain ⟨u,hu⟩ := exists_ne (1 : Q)
  intro ht
  obtain ⟨B,q,sep,cov⟩ := ht {1,u}
  have full (x : Q) : x ∈ B 0 := by
    obtain ⟨i,y,hy,he⟩ := cov (q 0 * x)
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact mul_left_cancel he ▸ hy
  exact hu (sep u (by simp) 1 (by simp) 0 0 1 (full 1) u (full u) (by simp)).1

theorem free_nonamenable : ¬ LeftFolner (FreeGroup (Fin 2)) := free_towers.nonamenable

example : Towers (FreeGroup (Fin 2)) 2 ∧ ¬ Towers (FreeGroup (Fin 2)) 1 :=
  ⟨free_towers, no_single_tower _⟩

-- Infinite and fixed coordinate orbits with the same two-tower quotient.
example (G : Type) [Group G] [Countable G] :
    ComparisonProperty (Wreath G FreeTowers.F FreeTowers.F) :=
  theoremA_c_regular G ⟨2,by decide,free_towers⟩

example : ComparisonProperty (Wreath FixedLamp.L FreeTowers.F Unit) ∧
    ¬ ∃ r : FreeTowers.F, ∀ i ∈ ({()} : Finset Unit), r • i ∉ ({()} : Finset Unit) :=
  ⟨fixed_coordinate _,fixed_no_displacement _⟩

-- For the identity quotient every finite return cover is already injectively labeled.
example {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MulAction (FreeGroup (Fin 2)) X] [ContinuousConstSMul (FreeGroup (Fin 2)) X]
    (hm : MulAction.IsMinimal (FreeGroup (Fin 2)) X) [Infinite X]
    (ha : TopologicallyAmenable (FreeGroup (Fin 2)) X)
    {V : Set X} (hv : IsOpen V) (hn : V.Nonempty) : Compares (FreeGroup (Fin 2)) V := by
  let π := MonoidHom.id (FreeGroup (Fin 2))
  have h := theoremC π Function.surjective_id hm free_nonamenable
  refine h.2.2 ?_ inferInstance ha ⟨2,by decide,free_towers⟩ V hv hn
  intro O ho ne
  have hit := (minimal_iff_hits _ _).mp hm
  obtain ⟨F,hF⟩ := exists_return_cover hit ho ne
  exact (mπ_one_iff π hit ho ne).mpr ⟨F,hF,Function.injective_id.injOn⟩

-- A trivial kernel gives a series of length zero in the series criterion.
example : ComparisonProperty (FreeGroup (Fin 2)) := by
  let π := MonoidHom.id (FreeGroup (Fin 2))
  have ser : HasSeries π.ker AmbientStep := by
    rw [show π.ker = ⊥ by ext x; exact Iff.rfl]
    exact HasSeries.trivial _
  exact theoremA (.series π Function.surjective_id
    (subgroup_of_towers ⟨2,by decide,free_towers⟩) ser)

-- An explicit infinite list of parameters and a failing choice.
example :
    let _ := Solenoid.second (fun n => Real.pi^(n+1)) Solenoid.pi_parameters
    Plane.Properties Dyadic.Second Solenoid.K₂ :=
  Solenoid.second_properties Solenoid.pi_parameters

example : ¬ Solenoid.Independent (fun _ => 0) :=
  fun h => h.ne_zero (some 0) rfl

#print axioms Ends.word_cost
#print axioms NormalSamples.finite_normal_of_leftFolner
#print axioms LampLabels.unchanged
#print axioms LampLabels.least_tag_not_open
#print axioms OrdinalSeries.theorem7_first
#print axioms OrdinalSeries.theorem7_second
#print axioms OrdinalSeries.third_arc
#print axioms Edition.finite_layers
#print axioms Edition.central
#print axioms Edition.lift_moves
#print axioms Edition.lemma4
#print axioms Edition.lemma5
#print axioms Edition.proposition6
#print axioms Edition.proposition2a
#print axioms Edition.proposition2b
#print axioms Compares.of_subgroup
#print axioms leftFolner_of_solvable
#print axioms Dyadic.first_kernel
#print axioms Dyadic.second_kernel
#print axioms Dyadic.second_series
#print axioms Plane.parts
#print axioms Plane.witnesses
#print axioms Plane.first_product
#print axioms Plane.comparison_by_inclusion
#print axioms Solenoid.first_faithful
#print axioms Solenoid.second_faithful
#print axioms Solenoid.first_fiber
#print axioms Solenoid.second_fiber

end Paper8
