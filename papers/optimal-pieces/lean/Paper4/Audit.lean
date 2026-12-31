import Paper4.RelativeBaire
import Paper4.Remarks
import Paper4.Lemma8
import Paper4.Lemma9
import Paper4.Construction4m
import Paper4.Construction3m
import Paper4.ConstructionFour
import Paper4.Lemma10
import Paper4.Lemma11
import Paper4.TranslationsApart
import Paper4.BallCovers
import Paper4.SphereEquidecomposition
import Paper4.RationalEnds
import Paper4.Mobius
import Paper4.EveryValue

/-!
# Paper 4: the axioms behind the main statements

Lean prints one line for each statement below. Every line has to name only the three standard axioms of Lean,
`propext`, `Classical.choice` and `Quot.sound`.
-/

-- Section 1.1, solutions of (1), the least number of pieces, and separated target balls
#print axioms Paper4.isSolution_iff
#print axioms Paper4.IsSolution.hasSolution
#print axioms Paper4.exists_of_minPieces_eq
#print axioms Paper4.baireMeasurable_iff_relative
#print axioms Paper4.not_meet_both
-- Section 1.2, the group `G_n` and the example of a rational ball
#print axioms Paper4.mem_ratMotions_iff
#print axioms Paper4.isClopen_ratBall
#print axioms Paper4.sphere_sqrt_two
-- Theorem 1, the lower bounds, and the numbers in Figure 1
#print axioms Paper4.lower_bound_real
#print axioms Paper4.lower_bound_rational
#print axioms Paper4.pieceNumber_table
-- Theorem 1 for `n ≥ 5` and for two copies
#print axioms Paper4.doubleSolution_four_mul_sub_two
#print axioms Paper4.optimalCounts_of_five_le
#print axioms Paper4.optimalCounts_two
-- Theorem 1 for `n = 3`
#print axioms Paper4.doubleSolution_three
#print axioms Paper4.optimalCounts_three
-- Theorem 1 for `n = 4`, and Theorem 1 for all `n ≥ 3` and `m ≥ 2`
#print axioms Paper4.doubleSolution_four
#print axioms Paper4.optimalCounts_four
#print axioms Paper4.theorem1
-- Section 2.1, open representatives and three pieces in each row
#print axioms Paper4.exists_openRows_of_baire
#print axioms Paper4.exists_openRows_of_dense
#print axioms Paper4.OpenRows.three_le
-- Section 2.2, motions near a boundary point, the types of rows, and the example at the end
#print axioms Paper4.exists_halfspaces
#print axioms Paper4.OpenRows.near_boundary
#print axioms Paper4.OpenRows.exists_central
#print axioms Paper4.OpenRows.not_two_rows
#print axioms Paper4.exists_dense_small_volume
-- Section 3, Lemma 2
#print axioms Paper4.exists_core
#print axioms Paper4.volume_le_of_marks
#print axioms Paper4.volume_le_of_open_marks
#print axioms Paper4.lemma2
-- Sections 3.4 and 3.5, two rows of type B and the count
#print axioms Paper4.volume_shell_lt
#print axioms Paper4.OpenRows.not_two_pairs
#print axioms Paper4.OpenRows.count
-- Section 4.1, the condition (7), ordinary Hall and clopen Hall for rows
#print axioms Paper4.expands_iff
#print axioms Paper4.ordinaryHall
#print axioms Paper4.clopenHall
-- Section 4.2, Lemma 3 and the upper bounds from one list of motions
#print axioms Paper4.combine
#print axioms Paper4.lemma3
#print axioms Paper4.IsSolution.similar
#print axioms Paper4.DoubleSolution.rational
#print axioms Paper4.DoubleSolution.real
-- Section 4.3, Lemmas 4 and 5 and the facts about free groups
#print axioms Paper4.lemma4
#print axioms Paper4.lemma4_cyclic
#print axioms Paper4.lemma5
#print axioms Paper4.isCyclic_of_commute
#print axioms Paper4.mem_zpowers_of_commute_zpow
-- Section 5.2, the identity after (10), (10), the angle of `u`, the blocks, their sums, and Lemma 6
#print axioms Paper4.mul_mul_self
#print axioms Paper4.word5_ne_zero
#print axioms Paper4.lift_pow_ne_one
#print axioms Paper4.psi_not_real
#print axioms Paper4.irrational_theta
#print axioms Paper4.block5_span
#print axioms Paper4.RotationData.Strong.sum
#print axioms Paper4.RotationData.exists_exponent
#print axioms Paper4.RotationData.exists_good
#print axioms Paper4.lemma6
-- Section 5.3, statements (11), (12) and (13)
#print axioms Paper4.RotationData.Good.axis_inter
#print axioms Paper4.RotationData.Good.exists_block
#print axioms Paper4.exists_sub_eq
#print axioms Paper4.exists_good_directions
-- Section 5.4, the cap and the ball that is matched in advance
#print axioms Paper4.RotationData.Good.exists_axis_bound
#print axioms Paper4.RotationData.Good.exists_small
#print axioms Paper4.RotationData.Small.centers
#print axioms Paper4.RotationData.Small.cap_norms
#print axioms Paper4.RotationData.Small.motion_ball_lt
#print axioms Paper4.RotationData.Small.move
#print axioms Paper4.RotationData.Small.capSystem
-- Sections 5.5 and 5.6, Lemma 7 and the center in the other rows
#print axioms Paper4.lemma7_a
#print axioms Paper4.lemma7_b
#print axioms Paper4.two_mul_card_sources
#print axioms Paper4.RotationData.Good.exists_center
#print axioms Paper4.Parts.isSolution
#print axioms Paper4.RotationData.Good.exists_solutions
-- Section 6, Lemma 8
#print axioms Paper4.CapSystem.sparse
#print axioms Paper4.CapSystem.near_unique
#print axioms Paper4.CapSystem.card_targets
#print axioms Paper4.lemma8
#print axioms Paper4.CapSystem.expands
-- Section 7, Lemma 9
#print axioms Paper4.card_points_le
#print axioms Paper4.edge_count
#print axioms Paper4.ShortChoices.branches
#print axioms Paper4.ShortChoices.peelable
#print axioms Paper4.Peelable.exists_matching
#print axioms Paper4.Peelable.exists_clopen_matching
#print axioms Paper4.Criterion.shortChoices
#print axioms Paper4.lemma9
#print axioms Paper4.lemma9_clopen
#print axioms Paper4.ShortChoices.criterion
-- Section 8, Lemma 10
#print axioms Paper4.rat_mem_iff
#print axioms Paper4.exists_rot3
#print axioms Paper4.exists_two4Hom
#print axioms Paper4.exists_residue_system
#print axioms Paper4.exists_matrix_approx
#print axioms Paper4.exists_matrix_system
#print axioms Paper4.exists_central
#print axioms Paper4.exists_letters
#print axioms Paper4.HyperSystem.count
#print axioms Paper4.HyperSystem.first_letter
#print axioms Paper4.HyperSystem.spread
#print axioms Paper4.lemma10
-- Section 8.7, Lemma 11
#print axioms Paper4.commonLength_spec
#print axioms Paper4.RootSystem.pairs
#print axioms Paper4.independent_words
#print axioms Paper4.exists_fourGeneral
#print axioms Paper4.lemma11
-- Section 9.3, the relations (59)
#print axioms Paper4.relation_one
#print axioms Paper4.relation_two
#print axioms Paper4.relation_three
#print axioms Paper4.relation_four
#print axioms Paper4.relation_five
#print axioms Paper4.refR_no_five
#print axioms Paper4.refR_no_run
-- Sections 9.4 to 9.7, Lemma 12
#print axioms Paper4.Zoom.uniformly
#print axioms Paper4.two_zeros
#print axioms Paper4.three_zeros
#print axioms Paper4.inner_refT
#print axioms Paper4.inner_before_refT
#print axioms Paper4.eventually_separated
#print axioms Paper4.exists_separated
#print axioms Paper4.MacroStart.form
#print axioms Paper4.ends_form
#print axioms Paper4.new_norm
#print axioms Paper4.new_source_norm
#print axioms Paper4.sphere_norm
#print axioms Paper4.old_source_norm
#print axioms Paper4.no_new_pair
#print axioms Paper4.FourData.Good.rationalTrace
#print axioms Paper4.FourSettles.words
#print axioms Paper4.FourSettles.marks
#print axioms Paper4.lemma12
-- Section 9.8, the center and the solution
#print axioms Paper4.exists_goodCenters
#print axioms Paper4.GoodCenters.exists_radius
#print axioms Paper4.FourData.Good.criterion
#print axioms Paper4.IsRowMatching.fill
-- Section 9.9, how far apart the translations point
#print axioms Paper4.OpenRows.exists_types
#print axioms Paper4.OpenRows.orbitSpan_ge
#print axioms Paper4.finrank_orbitSpan_of_isoclinic
#print axioms Paper4.volume_wedge
#print axioms Paper4.volume_three_rows
#print axioms Paper4.OpenRows.angle_gt
#print axioms Paper4.translations_apart
-- Section 10, Lemma 13
#print axioms Paper4.letter_relation
#print axioms Paper4.inverse_equation
#print axioms Paper4.endWeight_edge
#print axioms Paper4.endWeight_edge_of_not_integral
#print axioms Paper4.residueWeight_neg_of_ne_zero
#print axioms Paper4.residueWeight_edge_of_not_cast
#print axioms Paper4.residueWeight_edge_cast
#print axioms Paper4.residueWeight_edge
#print axioms Paper4.endWeight_vertex
#print axioms Paper4.lemma13
#print axioms Paper4.lemma13_quaternions
-- Section 11, Lemma 14, general position, the choice of the data and the conditions of Lemma 9
#print axioms Paper4.Approach.shallow
#print axioms Paper4.lemma14
#print axioms Paper4.lemma14_rational
#print axioms Paper4.Approach.move_zero_ne
#print axioms Paper4.det_columns
#print axioms Paper4.general_position
#print axioms Paper4.general_position_dense_open
#print axioms Paper4.Settles.words
#print axioms Paper4.Settles.marks
#print axioms Paper4.exists_goodData
#print axioms Paper4.RowData.Good.criterion
-- Section 12.1, Proposition 15
#print axioms Paper4.proposition15
#print axioms Paper4.exists_isFreeCyclic
-- Section 12.2, Lemma 16
#print axioms Paper4.lemma16
-- Section 12.3, Theorem 17, (90), and real spheres
#print axioms Paper4.exists_mirror
#print axioms Paper4.sphere_subset_closure
#print axioms Paper4.exists_free_rotations
#print axioms Paper4.theorem17_a
#print axioms Paper4.theorem17_b
#print axioms Paper4.theorem17_c
#print axioms Paper4.theorem17_c_lower
#print axioms Paper4.IsPacking.ncard_movedBy
#print axioms Paper4.theorem17
#print axioms Paper4.minPieces_ratSphere
#print axioms Paper4.sphere_open_decomposition
#print axioms Paper4.exists_sphere_solution
#print axioms Paper4.sphere_three_le
#print axioms Paper4.sphere_card_motions
#print axioms Paper4.theorem17_real
#print axioms Paper4.minPieces_sphere
-- Section 12.4, (91), Proposition 18 and the claims after it
#print axioms Paper4.exists_expanding_motions
#print axioms Paper4.proposition18
#print axioms Paper4.exists_translates_cover
#print axioms Paper4.exists_equidecomposable
#print axioms Paper4.ball_equidecomposable
#print axioms Paper4.le_of_ball_equidecomposable
#print axioms Paper4.sphere_equidecomposable
-- Section 13.1, gaps and Theorem 19
#print axioms Paper4.two_le_row
#print axioms Paper4.two_mul_le_minPieces
#print axioms Paper4.zpow_smul_gap
#print axioms Paper4.zlevel_unique
#print axioms Paper4.compl_union_eq_gap
#print axioms Paper4.two_le_gapNumber
#print axioms Paper4.theorem19_a
#print axioms Paper4.theorem19_b
#print axioms Paper4.theorem19_c_lower
#print axioms Paper4.theorem19_c
#print axioms Paper4.theorem19_d
#print axioms Paper4.three_cases
#print axioms Paper4.all_cases_occur
#print axioms Paper4.not_six_and_eight
-- Section 13.2, Lemma 20
#print axioms Paper4.abs_sum_density_lt
#print axioms Paper4.lemma20
-- Section 13.3, (94), (95) and the constrained minimum
#print axioms Paper4.lower_two
#print axioms Paper4.lower_three
#print axioms Paper4.minPieces_le_of_coveredBy
#print axioms Paper4.constrained_minimum
-- Section 13.4, Lemma 21, Proposition 22 and the number of motions
#print axioms Paper4.lemma21
#print axioms Paper4.pingpong
#print axioms Paper4.proposition22
#print axioms Paper4.few_motions
#print axioms Paper4.minPieces_eq_two_mul_iff
-- Section 14.1, Corollary 23 and the Möbius maps
#print axioms Paper4.corollary23
#print axioms Paper4.isReciprocal_ab
#print axioms Paper4.isReciprocal_ba
#print axioms Paper4.mobius_example
-- Section 14.2, (98), isometric actions, (99) and the value infinity
#print axioms Paper4.IsGap.notMem
#print axioms Paper4.gapNumber_eq_top
#print axioms Paper4.returns_of_totallyBounded
#print axioms Paper4.gapNumber_ratSphere
#print axioms Paper4.Residual.tendsto_factorial
#print axioms Paper4.Residual.gapNumber_eq_top
-- Sections 14.3 and 14.4, the value k and (100)
#print axioms Paper4.exists_pow_layer
#print axioms Paper4.le_of_coveredBy
#print axioms Paper4.coveredBy_valueSpace
#print axioms Paper4.gapNumber_valueSpace
#print axioms Paper4.exists_intervals
#print axioms Paper4.InfiniteOrbit.exists_exit
#print axioms Paper4.card_le_card_orbits
#print axioms Paper4.exists_orbit_choice
