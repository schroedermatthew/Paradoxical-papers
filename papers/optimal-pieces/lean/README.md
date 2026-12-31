# Lean proofs for *Optimal Piece Counts in the Banach–Tarski Theorem*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

- [Rows.lean](Paper4/Rows.lean) defines a solution of (1) and the least number of pieces, `minPieces`. The number can be `⊤`, which means that there is no solution.
- [ConstructionFour.lean](Paper4/ConstructionFour.lean) contains Theorem 1, `theorem1`, at the end of the file. The statement is spelled out in the definition of `OptimalCounts` in [Construction4m.lean](Paper4/Construction4m.lean), and the number `p(n, m)` in [LowerBounds.lean](Paper4/LowerBounds.lean).
- [Lemma2.lean](Paper4/Lemma2.lean) states Lemma 2, and [LowerBounds.lean](Paper4/LowerBounds.lean) the lower bounds in Theorem 1. [FreeRotations.lean](Paper4/FreeRotations.lean) states Lemma 6.
- [Lemma8.lean](Paper4/Lemma8.lean) states Lemma 8, and [Lemma9.lean](Paper4/Lemma9.lean) Lemma 9, the criterion for both sharp constructions. [Lemma10.lean](Paper4/Lemma10.lean), [Lemma11.lean](Paper4/Lemma11.lean) and [LettersFour.lean](Paper4/LettersFour.lean) state Lemmas 10, 11 and 12, and [Lemma13.lean](Paper4/Lemma13.lean) and [Lemma14.lean](Paper4/Lemma14.lean) their counterparts in dimension three.
- [TranslationsApart.lean](Paper4/TranslationsApart.lean) states the two claims in Section 9.9, at the end of the file.
- [Theorem17.lean](Paper4/Theorem17.lean) states the parts of Theorem 17, their conclusion `theorem17`, and the same for real spheres, `theorem17_real`, and [Proposition18.lean](Paper4/Proposition18.lean) Proposition 18, at the end of the file.
- [Gaps.lean](Paper4/Gaps.lean) defines gaps and the covering number `c` of Section 13.1, `gapNumber`. [Theorem19.lean](Paper4/Theorem19.lean) states parts (a), (b) and (c) of Theorem 19, and [EveryValue.lean](Paper4/EveryValue.lean) part (d), at the end of the file.
- [Proposition22.lean](Paper4/Proposition22.lean) states Proposition 22, and [RationalEnds.lean](Paper4/RationalEnds.lean) Corollary 23.
- [Audit.lean](Paper4/Audit.lean) lists the axioms behind each main statement.

## Paper and Lean

| Paper 4 | Lean | File |
|---|---|---|
| Section 1.1, solutions of (1) | `IsPacking`, `IsSolution`, `isSolution_iff` | [Rows](Paper4/Rows.lean) |
| Section 1.1, the least number of nonempty pieces | `HasSolution`, `minPieces`, `exists_of_minPieces_eq` | [Rows](Paper4/Rows.lean) |
| Section 1.1, the relative and the ambient property of Baire agree | `baireMeasurable_iff_relative` | [RelativeBaire](Paper4/RelativeBaire.lean) |
| Section 1.1, no piece can reach two separated targets | `not_meet_both` | [Remarks](Paper4/Remarks.lean) |
| Section 1.2, the group `G_n` and the motions that preserve the orientation | `ratMotions`, `directMotions`, `mem_ratMotions_iff` | [RationalMotions](Paper4/RationalMotions.lean), [MotionMatrix](Paper4/MotionMatrix.lean) |
| Section 1.2, the rational ball is clopen, and the example `r² = √2` | `isClopen_ratBall`, `sphere_sqrt_two` | [Remarks](Paper4/Remarks.lean) |
| **Theorem 1** | `theorem1` | [ConstructionFour](Paper4/ConstructionFour.lean) |
| Theorem 1, the statement for one pair `n`, `m` | `OptimalCounts`, `optimalCounts_of_doubleSolution` | [Construction4m](Paper4/Construction4m.lean) |
| Theorem 1, the lower bounds for real and for rational balls | `pieceNumber`, `lower_bound_real`, `ratBall`, `lower_bound_rational` | [LowerBounds](Paper4/LowerBounds.lean) |
| Theorem 1 for `n ≥ 5`, and for two copies | `optimalCounts_of_five_le`, `optimalCounts_two` | [Construction4m](Paper4/Construction4m.lean) |
| Theorem 1 for `n = 3` | `optimalCounts_three` | [Construction3m](Paper4/Construction3m.lean) |
| Theorem 1 for `n = 4` and `m ≥ 3` | `optimalCounts_four` | [ConstructionFour](Paper4/ConstructionFour.lean) |
| Figure 1, the numbers | `pieceNumber_table` | [LowerBounds](Paper4/LowerBounds.lean) |
| Section 2.1, (3), real and rational | `OpenRows`, `exists_openRows_of_baire`, `exists_openRows_of_dense` | [OpenRows](Paper4/OpenRows.lean), [LowerBounds](Paper4/LowerBounds.lean) |
| Section 2.1, two pieces are not enough for a row | `not_dense_two`, `three_le` | [Shell](Paper4/Shell.lean) |
| Section 2.2, motions that miss a boundary point | `near_boundary`, `exists_halfspaces`, `exists_central` | [OpenRows](Paper4/OpenRows.lean) |
| Section 2.2, (4) | `not_two_rows` | [OpenRows](Paper4/OpenRows.lean) |
| Section 2.2, at most one row of type A | `pieceNumber_le` | [LowerBounds](Paper4/LowerBounds.lean) |
| End of Section 2.2, dense open sets with little volume | `exists_dense_small_volume` | [Remarks](Paper4/Remarks.lean) |
| **Lemma 2** | `lemma2` | [Lemma2](Paper4/Lemma2.lean) |
| Lemma 2 in the form in which it is used, and for invariant finite measures positive on nonempty open subsets of each domain | `volume_le_of_open_marks`, `volume_le_of_marks` | [Lemma2](Paper4/Lemma2.lean), [VolumeInequality](Paper4/VolumeInequality.lean) |
| Section 3.1, a point with three edges that lead on forever | `core`, `two_le_links_core`, `exists_core` | [Core](Paper4/Core.lean) |
| Section 3.4, more than half of a thin shell | `shell`, `missed`, `volume_shell_lt` | [Shell](Paper4/Shell.lean) |
| Section 3.4, two rows of type B | `not_two_pairs` | [RowCount](Paper4/RowCount.lean) |
| Section 3.5 | `short_rows`, `card_short_rows`, `count` | [RowCount](Paper4/RowCount.lean) |
| Section 4.1, (7), ordinary Hall and clopen Hall | `Expands`, `expands_iff`, `ordinaryHall`, `clopenHall` | [Matching](Paper4/Matching.lean), [Neighbors](Paper4/Neighbors.lean), [ClopenHall](Paper4/ClopenHall.lean) |
| **Lemma 3** | `lemma3` | [Combine](Paper4/Combine.lean) |
| Lemma 3 for relatively open pieces, as it is used | `combine` | [Combine](Paper4/Combine.lean) |
| Section 4.2, other centers and radii | `similar`, `exists_radius` | [Combine](Paper4/Combine.lean), [DoubleSolution](Paper4/DoubleSolution.lean) |
| Section 4.2, one list for the rational ball and for real balls | `DoubleSolution`, `rational`, `real` | [DoubleSolution](Paper4/DoubleSolution.lean) |
| **Lemma 4** | `lemma4`, `lemma4_cyclic` | [EdgeCount](Paper4/EdgeCount.lean) |
| Section 4.3, (8) for motions in a group | `card_edges_le_of_motions` | [Proposition15](Paper4/Proposition15.lean) |
| **Lemma 5** | `lemma5`, `lemma5_of_mem` | [EdgeCount](Paper4/EdgeCount.lean) |
| Section 4.3, commuting elements of a free group | `isCyclic_of_commute`, `exists_between`, `mem_zpowers_of_commute_zpow` | [FreeFacts](Paper4/FreeFacts.lean) |
| Section 5.2, (10) and the identity in its proof | `mul_mul_self`, `word5_ne_zero` | [Quaternions](Paper4/Quaternions.lean) |
| Section 5.2, the groups generated by `u` and `s` and by positive powers of them | `lift_gen_not_real`, `lift_pow_ne_one`, `psi_not_real` | [Quaternions](Paper4/Quaternions.lean) |
| Section 5.2, the angle `θ`, and `θ/π` is irrational | `theta`, `genU_true_pow`, `irrational_theta` | [QuaternionRep](Paper4/QuaternionRep.lean) |
| Section 5.2, square roots of `u` and `s`, and quaternions that commute with the same one | `rootU`, `comm_of_comm` | [QuaternionRep](Paper4/QuaternionRep.lean) |
| Section 5.2, unit quaternions as rotations of the spaces of dimension three, four and five | `psiU`, `conj3Hom`, `two4Hom`, `conj5Hom` | [QuaternionRep](Paper4/QuaternionRep.lean), [Blocks](Paper4/Blocks.lean), [BlockFour](Paper4/BlockFour.lean), [SymmetricMatrices](Paper4/SymmetricMatrices.lean) |
| Section 5.2, the powers of `b` fix only the axis | `conj3Hom_pow_eq_self`, `two4Hom_pow_eq_self`, `conj5Hom_pow_eq_self` | [Blocks](Paper4/Blocks.lean), [BlockFour](Paper4/BlockFour.lean), [SymmetricMatrices](Paper4/SymmetricMatrices.lean) |
| Section 5.2, the vectors `z_i` in blocks of dimension three and four | `Frame`, `norms`, `components`, `outside` | [Blocks](Paper4/Blocks.lean) |
| Section 5.2, stabilizers in the block of dimension five | `exists_eigenline`, `exists_common_axis` | [SymmetricMatrices](Paper4/SymmetricMatrices.lean) |
| Section 5.2, the blocks of dimension three, four and five | `block3_strong`, `block4_strong`, `block5_strong` | [Blocks](Paper4/Blocks.lean), [BlockFour](Paper4/BlockFour.lean), [BlockFive](Paper4/BlockFive.lean) |
| Section 5.2, the span in (iii), and the block of dimension five | `shifts`, `block5_span` | [GoodDirections](Paper4/GoodDirections.lean), [BlockFive](Paper4/BlockFive.lean) |
| Section 5.2, sums of blocks | `Strong.sum`, `exists_exponent` | [BlockSum](Paper4/BlockSum.lean), [Lemma6](Paper4/Lemma6.lean) |
| **Lemma 6** | `lemma6` | [FreeRotations](Paper4/FreeRotations.lean) |
| Lemma 6 in the form in which it is used | `Good`, `Rational`, `exists_good` | [RotationSystem](Paper4/RotationSystem.lean), [Solutions](Paper4/Solutions.lean), [Lemma6](Paper4/Lemma6.lean) |
| Section 5.3, (11) and (12) | `axis_inter`, `exists_block` | [RotationSystem](Paper4/RotationSystem.lean) |
| Section 5.3, (13) | `exists_sub_eq`, `exists_return`, `exists_inner_pos`, `exists_good_directions` | [GoodDirections](Paper4/GoodDirections.lean) |
| Section 5.4, the inequality with `ε` | `exists_axis_bound` | [CapChoice](Paper4/CapChoice.lean) |
| Sections 5.3 and 5.4, (14) to (22) | `motion`, `cap`, `Small`, `Small.centers`, `Small.cap_norms`, `Small.motion_ball_lt`, `up`, `exists_small` | [CapGeometry](Paper4/CapGeometry.lean), [CapVerify](Paper4/CapVerify.lean), [CapChoice](Paper4/CapChoice.lean) |
| **Lemma 7** (a) | `lemma7_a`, `card_rows_le` | [LostSources](Paper4/LostSources.lean), [RotationRows](Paper4/RotationRows.lean) |
| Lemma 7 (b) | `RowApart`, `lemma7_b` | [LostSources](Paper4/LostSources.lean) |
| Section 5.6, (23) and the center in the other rows | `two_mul_card_sources`, `expands_holes`, `exists_center` | [LostSources](Paper4/LostSources.lean), [CenterRows](Paper4/CenterRows.lean) |
| Sections 5.5 and 5.6, the parts together | `Parts`, `Parts.isSolution`, `Good.exists_solutions` | [Glue](Paper4/Glue.lean), [Solutions](Paper4/Solutions.lean) |
| Section 6.1, (24) to (27) | `CapSystem`, `capSystem`, `Small.move`, `lost_unique`, `special_inj`, `sparse`, `near_unique`, `card_reserved` | [CapSystem](Paper4/CapSystem.lean), [CapVerify](Paper4/CapVerify.lean), [LostSources](Paper4/LostSources.lean), [CapExpansion](Paper4/CapExpansion.lean) |
| Section 6.2, (28) to (31) | `card_zero_rest`, `card_rows`, `Sparse.card_le`, `card_rows'` | [Runs](Paper4/Runs.lean), [CapCount](Paper4/CapCount.lean) |
| Section 6.3, Lemma 5 for `b` and `t⁻¹ b t` | `Good.two` | [CapGeometry](Paper4/CapGeometry.lean) |
| Section 6.3, (34), (35) and the arithmetic at the end | `card_fixed`, `card_overlap`, `card_moving`, `count_arith` | [CapExpansion](Paper4/CapExpansion.lean) |
| **Lemma 8** for the open, the closed and the rational ball | `lemma8` | [Lemma8](Paper4/Lemma8.lean) |
| Section 6, for any action that satisfies the hypotheses | `card_targets`, `CapSystem.expands`, `exists_solution`, `exists_clopen_solution` | [CapExpansion](Paper4/CapExpansion.lean), [Construction](Paper4/Construction.lean) |
| Section 6.4, the solution with `4m - 2` pieces | `doubleSolution_four_mul_sub_two` | [Construction4m](Paper4/Construction4m.lean) |
| Section 7.1, marks, forced choices and walks between sources | `IsMark`, `ChoiceStep`, `IsWalk` | [Layers](Paper4/Layers.lean) |
| **Lemma 9** | `Criterion`, `lemma9`, `lemma9_clopen` | [Lemma9](Paper4/Lemma9.lean) |
| Lemma 9, the conditions as the proof uses them | `ShortChoices`, `Criterion.shortChoices`, `ShortChoices.criterion` | [ShortChoices](Paper4/ShortChoices.lean), [Lemma9](Paper4/Lemma9.lean) |
| Section 7.3, (36) to (39) | `card_points_le`, `edge_count`, `forest`, `exists_long_walk`, `marks_sparse`, `card_of_mark`, `branches`, `peelable` | [Layers](Paper4/Layers.lean), [ShortChoices](Paper4/ShortChoices.lean), [WordForest](Paper4/WordForest.lean) |
| Section 7.4, the forced targets are matched in stages | `forced`, `Peelable`, `Peelable.surplus`, `Peelable.expands`, `exists_matching`, `exists_clopen_matching` | [Peeling](Paper4/Peeling.lean) |
| Section 8.2, rational numbers that are integral at `p`, and (40) | `rat_mem_iff`, `exists_approx`, `exists_matrix_approx`, `exists_matrix_system` | [CentralChoice](Paper4/CentralChoice.lean), [CentralLetters](Paper4/CentralLetters.lean), [Lemma13](Paper4/Lemma13.lean) |
| Section 8.3, every rotation in dimension four comes from two quaternions | `exists_rot3`, `exists_two4Hom` | [Lemma10](Paper4/Lemma10.lean) |
| Section 8.3, (42) | `redH_squares`, `exists_central`, `not_fixed_of_re` | [CentralLetters](Paper4/CentralLetters.lean), [CentralChoice](Paper4/CentralChoice.lean) |
| Sections 8.4 and 8.5, (46) and (47) | `Red`, `ExitOne`, `ExitTwo`, `ExitLetter`, `exitLetter_affP` | [ResiduesFour](Paper4/ResiduesFour.lean), [SystemChoice](Paper4/SystemChoice.lean) |
| Section 8.5, the number of edges | `card_edges_lt`, `FewExits`, `count_edges`, `count` | [TreeCount](Paper4/TreeCount.lean), [ExitCount](Paper4/ExitCount.lean) |
| Section 8.5, (48) and the images of zero | `center_ne`, `first_letter` | [FirstLetter](Paper4/FirstLetter.lean) |
| Section 8.6, (44) and (45) | `triple_unique`, `exists_parameters`, `HyperSystem`, `exists_letters` | [Parameters](Paper4/Parameters.lean), [ExitCount](Paper4/ExitCount.lean), [SystemChoice](Paper4/SystemChoice.lean) |
| **Lemma 10** | `lemma10`, `Spread`, `HyperSystem.spread` | [Lemma10](Paper4/Lemma10.lean), [CenterFour](Paper4/CenterFour.lean), [CenterSystem](Paper4/CenterSystem.lean) |
| Section 8.7, the matrices, (49) and (50) | `RootSystem`, `gd_eq`, `commonLength`, `commonLength_spec`, `pairs`, `independent_words` | [FourWords](Paper4/FourWords.lean) |
| **Lemma 11** | `lemma11` | [Lemma11](Paper4/Lemma11.lean) |
| Lemma 11, the determinant and the form in which it is used | `quadPoly_ne_zero`, `FourGeneral`, `exists_fourGeneral` | [GeneralFour](Paper4/GeneralFour.lean), [FourPosition](Paper4/FourPosition.lean) |
| Section 9.1, the rows and their data | `FourData`, `refR`, `refW`, `refE4`, `refD4`, `refL` | [FourData](Paper4/FourData.lean), [MacroFour](Paper4/MacroFour.lean), [FourExact](Paper4/FourExact.lean) |
| Sections 9.1 and 9.2, forced choices, marks and depths | `Arrow`, `Marked`, `Bare`, `Walk`, `arrow_depth`, `mark_depth`, `bare_depth` | [FourData](Paper4/FourData.lean) |
| Section 9.2, (53) to (58) | `ExactWalk`, `exactWalk` | [FourExact](Paper4/FourExact.lean) |
| Section 9.3, (59) and its five relations | `relation_one`, `relation_two`, `relation_three`, `relation_four`, `relation_five`, `refR_no_five`, `refR_no_run` | [MacroFour](Paper4/MacroFour.lean) |
| Section 9.4, rescaling and (62) | `cube`, `exists_zoom`, `Zoom.uniformly`, `no_long_cubic_run` | [Cubic](Paper4/Cubic.lean) |
| Section 9.4, (60) and (61) | `two_zeros`, `three_zeros`, `atTriple_of_two`, `false_of_three` | [Cubic](Paper4/Cubic.lean), [SecondLimit](Paper4/SecondLimit.lean) |
| Section 9.5, walks when all angles tend to zero | `MacroWalk`, `length_lt`, `macroWalk` | [MacroWalk](Paper4/MacroWalk.lean), [SecondLimit](Paper4/SecondLimit.lean) |
| Section 9.5, (64), and the five inner products in Section 9.6 | `refT`, `inner_refT`, `inner_before_refT` | [MacroFour](Paper4/MacroFour.lean) |
| Sections 9.5 and 9.6, (65) and (66), walks from a mark | `MacroStart.form`, `ends_form`, `StartForm`, `Reserved`, `Separated` | [MacroStart](Paper4/MacroStart.lean), [FirstLimit](Paper4/FirstLimit.lean), [Lemma12](Paper4/Lemma12.lean) |
| Lemma 12, the first three statements | `eventually_separated`, `exists_separated` | [Lemma12](Paper4/Lemma12.lean) |
| Lemma 12, the fourth statement | `words`, `marks` | [FourMarks](Paper4/FourMarks.lean) |
| **Lemma 12** | `FourData.Good.rationalTrace`, `lemma12` | [LettersFour](Paper4/LettersFour.lean) |
| Section 9.8, (67), the centers and radii of the small balls | `GoodCenters`, `exists_goodCenters`, `exists_radius` | [CenterFour](Paper4/CenterFour.lean) |
| Section 9.8, the conditions of Lemma 9 | `Holes`, `new_norm`, `new_source_norm`, `sphere_norm`, `old_source_norm`, `no_new_pair`, `walk_four`, `FourData.Good.criterion` | [FourChoices](Paper4/FourChoices.lean) |
| Section 9.8, the solution with `4m - 3` pieces | `fill`, `doubleSolution_four` | [Fill](Paper4/Fill.lean), [ConstructionFour](Paper4/ConstructionFour.lean) |
| Section 9.9, three rows with three pieces, one of each type | `TypeA`, `TypeB`, `TypeC`, `exists_types` | [RowTypes](Paper4/RowTypes.lean) |
| Section 9.9, the images of `w` span at least three dimensions, so `R` is not isoclinic | `orbitSpan`, `orbitSpan_ge`, `finrank_orbitSpan_of_isoclinic` | [SpanOfShifts](Paper4/SpanOfShifts.lean) |
| Section 9.9, the angle, the volume of a wedge | `volume_wedge` | [Wedge](Paper4/Wedge.lean) |
| Section 9.9, the angle, occupied sources and (68) | `occupied`, `volume_oneLeft`, `volume_three_rows`, `angle_gt` | [Occupied](Paper4/Occupied.lean), [OccupiedVolume](Paper4/OccupiedVolume.lean), [ThreeRows](Paper4/ThreeRows.lean), [TranslationsApart](Paper4/TranslationsApart.lean) |
| Section 9.9, both claims for real and rational balls | `translations_apart` | [TranslationsApart](Paper4/TranslationsApart.lean) |
| Section 10.1, rotations from quaternions | `rotQ`, `rotQ_axisQ`, `exists_rotQ`, `IsRatQ` | [QuaternionRotations](Paper4/QuaternionRotations.lean) |
| Section 10.1, the reduction modulo `p` and (69) | `redH`, `exists_residue_system`, `redH_offset`, `Reduces`, `offset_mul`, `inverse_equation` | [Reduction](Paper4/Reduction.lean), [Lemma13](Paper4/Lemma13.lean) |
| Section 10.2, the two weights and (70) to (72) | `endWeight`, `letter_relation`, `endWeight_edge`, `endWeight_vertex`, `card_edges_le_of_weights`, `card_edges_le_of_reduces` | [Reduction](Paper4/Reduction.lean), [EdgeWeights](Paper4/EdgeWeights.lean) |
| Section 10.2, exact weight sums in the proof of (71) and (72) | `residueWeight_edge_cast`, `residueWeight_edge_of_not_cast`, `endWeight_edge_of_not_integral`, `residueWeight_neg_of_ne_zero` | [EdgeWeights](Paper4/EdgeWeights.lean), [Reduction](Paper4/Reduction.lean) |
| **Lemma 13** | `lemma13`, `lemma13_quaternions` | [Lemma13](Paper4/Lemma13.lean) |
| Section 11.1, the rows, the reference data and (73) | `RowData`, `refE`, `refD`, `Angles`, `Approach` | [RowLimits](Paper4/RowLimits.lean), [LimitWalk](Paper4/LimitWalk.lean) |
| Section 11.2, depths and (74) | `depth`, `depth_of_eq`, `depthEdge_of`, `depthMark_of`, `mark_limit`, `Approach.shallow` | [Depth](Paper4/Depth.lean), [RowLimits](Paper4/RowLimits.lean) |
| Section 11.2, the phase of a point, and the zero in (81) | `wave`, `phase_unique`, `exists_descending_zero` | [Phase](Paper4/Phase.lean) |
| Section 11.3, (82) | `no_long_run` | [Phase](Paper4/Phase.lean) |
| Section 11.4, (83) | `IsLimitWalk.abs_step`, `IsLimitWalk.abs_sub_le`, `pin_sep` | [LimitWalk](Paper4/LimitWalk.lean) |
| Section 11.4, (84) and (85) | `exists_low_pin`, `no_pins_around` | [LimitWalk](Paper4/LimitWalk.lean) |
| Section 11.4, the length of a walk and two marks | `walkBound`, `length_le`, `no_two_marks` | [LimitWalk](Paper4/LimitWalk.lean) |
| **Lemma 14** | `lemma14` | [Lemma14](Paper4/Lemma14.lean) |
| Lemma 14, the last sentence | `lemma14_rational` | [Lemma14](Paper4/Lemma14.lean) |
| Section 11.5, (86) | `general_position_dense_open` | [Lemma11](Paper4/Lemma11.lean) |
| (86), the determinant and the form in which it is used | `det_columns`, `triPoly_ne_zero`, `InGeneralPosition`, `general_position` | [GeneralPosition](Paper4/GeneralPosition.lean) |
| Section 11.5, (87) | `words`, `marks` | [MarkLimit](Paper4/MarkLimit.lean) |
| Section 11.6, the choice of the motions, the conditions of Lemma 9 and the solutions | `Approach.move_zero_ne`, `exists_goodData`, `RowData.Good.criterion`, `doubleSolution_three` | [Construction3m](Paper4/Construction3m.lean), [RowChoices](Paper4/RowChoices.lean) |
| **Proposition 15** | `IsFreeCyclic`, `expands_three`, `proposition15` | [Proposition15](Paper4/Proposition15.lean) |
| Proposition 15, the last sentence | `exists_isFreeCyclic` | [Proposition15](Paper4/Proposition15.lean) |
| **Lemma 16** | `lemma16` | [SphereRows](Paper4/SphereRows.lean) |
| Section 12.3, rational rotations, (89), and the rational points are dense in the sphere | `ratRotations`, `ratSphere`, `exists_mirror`, `sphere_subset_closure` | [RationalSpheres](Paper4/RationalSpheres.lean) |
| Section 12.3, any number of free rational rotations with cyclic stabilizers | `rot_injective`, `exists_free_rotations` | [FreeRotations](Paper4/FreeRotations.lean) |
| **Theorem 17** (a) | `theorem17_a` | [Theorem17](Paper4/Theorem17.lean) |
| Theorem 17 (b) | `SphereRows`, `exists_missed`, `three_le`, `theorem17_b` | [SphereRows](Paper4/SphereRows.lean), [Theorem17](Paper4/Theorem17.lean) |
| Theorem 17 (c), `m + 2` rotations are enough | `expands_common`, `proposition15_common`, `ncard_range_commonMotions`, `theorem17_c` | [CommonMotions](Paper4/CommonMotions.lean), [Theorem17](Paper4/Theorem17.lean) |
| Theorem 17 (c), (90), and fewer are not enough | `movedBy`, `ncard_movedBy`, `card_motions`, `theorem17_c_lower` | [FewMotions](Paper4/FewMotions.lean), [SphereRows](Paper4/SphereRows.lean), [Theorem17](Paper4/Theorem17.lean) |
| Theorem 17, the conclusion: one decomposition attains both minima | `HasSolutionWith`, `theorem17`, `minPieces_ratSphere` | [Theorem17](Paper4/Theorem17.lean) |
| After Theorem 17, the interiors of the closures | `open_decomposition`, `sphere_open_decomposition` | [SphereCombine](Paper4/SphereCombine.lean), [Theorem17](Paper4/Theorem17.lean) |
| After Theorem 17, real spheres and pieces with the property of Baire | `combine_univ`, `exists_sphere_solution`, `sphere_three_le`, `sphere_card_motions` | [SphereCombine](Paper4/SphereCombine.lean), [Theorem17](Paper4/Theorem17.lean) |
| After Theorem 17, both minima on real spheres | `theorem17_real`, `minPieces_sphere` | [Theorem17](Paper4/Theorem17.lean) |
| Section 12.4, equidecomposable sets | `Equidecomposable`, `equidecomposable_of_expandsInto` | [Equidecomposition](Paper4/Equidecomposition.lean) |
| **Proposition 18** and (91) | `exists_expanding_motions`, `proposition18` | [Proposition18](Paper4/Proposition18.lean) |
| After Proposition 18, the assumptions always hold | `exists_translates_cover`, `exists_equidecomposable` | [BallCovers](Paper4/BallCovers.lean) |
| After Proposition 18, two clopen rational balls of radii `R ≥ r` | `le_of_ball_equidecomposable`, `ball_equidecomposable` | [BallCovers](Paper4/BallCovers.lean) |
| End of Section 12.4, clopen subsets of a rational sphere | `exists_ratRotation`, `exists_rotation_cover`, `sphere_equidecomposable` | [RationalSpheres](Paper4/RationalSpheres.lean), [SphereEquidecomposition](Paper4/SphereEquidecomposition.lean) |
| Section 13.1, `p_m ≥ 2m` | `two_le_row`, `two_mul_le_minPieces` | [Gaps](Paper4/Gaps.lean), [Theorem19](Paper4/Theorem19.lean) |
| Section 13.1, gaps, the number `c`, and `c ≥ 2` | `IsGap`, `CoveredBy`, `gapNumber`, `two_le_gapNumber` | [Gaps](Paper4/Gaps.lean) |
| Section 13.1, the levels of a gap for all integers are disjoint | `zpow_smul_gap`, `zlevel_unique` | [Gaps](Paper4/Gaps.lean) |
| Section 13.1, a copy with two pieces leaves a gap | `compl_union_eq_gap`, `exists_gap_of_two` | [Gaps](Paper4/Gaps.lean) |
| **Theorem 19** (a) and (b) | `theorem19_a`, `theorem19_b` | [Theorem19](Paper4/Theorem19.lean) |
| Theorem 19 (c) | `theorem19_c_lower`, `theorem19_c` | [Theorem19](Paper4/Theorem19.lean) |
| Theorem 19 (d) | `theorem19_d` | [EveryValue](Paper4/EveryValue.lean) |
| After Theorem 19 and at the end of Section 14, the three cases, and all of them occur | `three_cases`, `not_six_and_eight`, `all_cases_occur` | [Theorem19](Paper4/Theorem19.lean), [EveryValue](Paper4/EveryValue.lean) |
| After Theorem 19, the minimum `2 + c(m - 1)` | `constrained_minimum` | [Theorem19](Paper4/Theorem19.lean) |
| **Lemma 20** | `lemma20` | [Remainder](Paper4/Remainder.lean) |
| Section 13.2, (93) and the choice of the path | `abs_sum_density_lt`, `exists_closed_path` | [Remainder](Paper4/Remainder.lean) |
| Section 13.3, (94) | `lower_two`, `lower_three` | [Gaps](Paper4/Gaps.lean) |
| Section 13.3, (95) | `exists_packing`, `minPieces_le_of_coveredBy` | [Theorem19](Paper4/Theorem19.lean) |
| Section 13.4, finite and infinite words | `Word`, `exists_smul_empty`, `ends` | [Words](Paper4/Words.lean) |
| **Lemma 21** | `lemma21` | [Itineraries](Paper4/Itineraries.lean) |
| **Proposition 22** | `HasTwoPairs`, `HasMapToEnds`, `proposition22` | [TwoPieces](Paper4/TwoPieces.lean), [Proposition22](Paper4/Proposition22.lean) |
| Proposition 22, reduced words move a set into a disjoint one | `pingpong` | [Itineraries](Paper4/Itineraries.lean) |
| Section 13.4, `m + 1` different motions | `HasSolutionWithMotions`, `few_motions`, `minPieces_eq_two_mul_iff` | [FewMotions](Paper4/FewMotions.lean), [Proposition22](Paper4/Proposition22.lean) |
| **Corollary 23** | `corollary23`, `exists_ladder` | [RationalEnds](Paper4/RationalEnds.lean) |
| Section 14.1, integral Möbius maps | `RationalLine`, `isReciprocal_ab`, `isReciprocal_ba`, `mobius_example` | [Mobius](Paper4/Mobius.lean) |
| Section 14.2, (98) | `Returns`, `IsGap.notMem` | [Recurrence](Paper4/Recurrence.lean) |
| Section 14.2, `c = ∞` if one point returns under every motion, and actions that preserve a totally bounded metric | `gapNumber_eq_top`, `returns_of_totallyBounded` | [Recurrence](Paper4/Recurrence.lean) |
| Section 14.2, `c = ∞` for the rational spheres | `gapNumber_ratSphere` | [SphereGaps](Paper4/SphereGaps.lean) |
| Section 14.2, (99) and the value `∞` | `Residual`, `tendsto_factorial`, `gapNumber_eq_top` | [Recurrence](Paper4/Recurrence.lean) |
| Section 14.3, the space for the value `k` | `Layers`, `exists_pow_layer`, `SmallSubgroup`, `ValueSpace` | [EveryValue](Paper4/EveryValue.lean) |
| Section 14.3, at least `k` translates, and `k` are enough | `le_of_coveredBy`, `coveredBy_valueSpace`, `gapNumber_valueSpace` | [EveryValue](Paper4/EveryValue.lean) |
| Section 14.4, the intervals and (100) | `exists_intervals`, `InfiniteOrbit.exists_exit`, `card_le_card_orbits`, `exists_orbit_choice` | [InfiniteOrbits](Paper4/InfiniteOrbits.lean) |

## Where the details differ

- **Limits.** Where the text passes to a subsequence, Lean takes a limit along an ultrafilter. So one choice is enough for all points of a walk and for all of its steps.
- **The rational ball.** Lean treats the rational ball, the open and the closed real ball by one statement about a set with a map into the space. The text says that the same tests are used in all three cases. For Theorem 1 in dimension three, `Carries.walk` and `Carries.mark` turn walks and marks in the rational ball into walks and marks in the real ball. So Lean does not use `lemma14_rational` there. In Lemma 8 Lean passes from the open real ball to the rational ball. The motions are rational, so a target in the rational ball has the same neighbors in both.
- **Section 2.2, (4).** The paper treats zero central motions first, then chooses one whose image approaches the boundary point. Lean intersects the finitely many neighborhoods before using density. This also handles the empty intersection.
- **Lemma 2.** Lean restricts the volume to `S` and starts the removal with the whole space instead of `S`. After the first step the sets are the same. The number `δ` has the form `1/(k + 1)`.
- **Lemma 3.** The text chooses the open sets `W_i` inside the ball. Lean shows that every open set with the rational points `C_i` lies there. The paper separates the interior and the sphere. Lean bounds the missed set by the closed ball minus the open union and proves directly that this has empty interior. The row indices in Lemma 3 are finite, so they meet the countability assumption used in `combine` and `clopenHall`.
- **Sections 4.3 and 8.2.** The text shows briefly that a commutative subgroup of a free group is cyclic and that there are arbitrarily large primes `p ≡ 1 (mod 4)`. Lean takes both facts from Mathlib.
- **Section 5.4.** Lean expresses the different norms in (20) by one function of the norm, `level`. It has a different value on each of the balls and on the cap.
- **Lemma 9.** The proof in Lean works with words in all labels, where an identity label stands for the empty word. The inequalities are multiplied out. `Criterion.shortChoices` passes from the printed conditions to this form.
- **Sections 7.4 and 8.5, components.** Where the text adds over the connected components of a finite set, Lean splits off one part after the other. There a set of targets counts as connected if it does not fall into two parts without a common source.
- **Lengths of walks.** The text divides a walk into runs and stretches and adds their lengths. Lean looks for the next B edge, or for the next step of the largest color, in a window of the corresponding length. The bounds are the same, 146 in dimension four and `D_p = 3 D_{p-1} + 64` in dimension three.
- **Lemmas 10 and 13.** The bound for the number of edges is multiplied out, `L |K| ≤ (L + 1) |Y|`. In Lemma 10 Lean states how close the rational rotations are by the images of the four unit vectors.
- **(43).** Lean says that the trace `x` of each of these matrices satisfies `x² ≠ 4`. The text uses the consequence that they are not scalar.
- **Lemma 11 and (86).** Lean states them for rotations written as matrices in `SO(4)` and `SO(3)`. The later proofs in Lean use independence of the vectors `g e` in another form: a vector is zero if its images under the inverse words are perpendicular to `e`.
- **Sections 9.1 and 9.2.** In the limits Lean allows any size `b` of the translation in row B with `b/δ → 0`. In the text and in Lemma 12 this is `b = δ²`. The positive multiples of the vector `T` are described by their coordinates.
- **Section 9.7.** The paper invokes Lemma 10. Lean uses its construction in quaternion coordinates through `exists_rational_letters`. The same choices of central and translated letters give the three conclusions, and `symm_mem_ratPoints` checks that the inverse rotations also preserve rational points.
- **Section 9.9.** The text composes the motions of each of the three rows with the inverse of a central one. Lean keeps the given motions and writes this composition into the statements. So `R` and `w` contain the inverse of the first central motion of row B. The angle in row C does not change under the composition. For the dimension bound, Lean takes the inner radius close enough to the outer radius for both row C translations as well as the row B translation. This gives a witness halfway between the radii where the paper uses continuity.
- **Section 10.2.** The facts about eigenvectors of two by two matrices are proved with coordinates.
- **Lemma 14 and (87).** The text speaks of all data close enough to given ones, all small enough `δ` and every `t` with `0 < t < δ²`. Lean states both results for every family of data that approaches the given ones with `δ → 0` and `0 < t < δ²`. The two forms are equivalent. The proof of `exists_goodData` uses the form in the text.
- **Section 12.3.** Lean proves the lower bounds once, for any dense set of targets. The text proves them for the rational points and then says what changes on a real sphere. For the upper bound with `m + 2` rotations, Lean obtains matchings on the punctured rational and real spaces and restricts them to spheres. The paper gives the neighbor count directly on a sphere.
- **Sections 13.2 and 13.4.** The sequence of zeros and ones is numbered from zero. A word is a sequence of letters that may end, and the topology of the words is written as a product topology.
- **Sections 14.3 and 14.4.** Lean shows that a cover by `n` translates needs `n ≥ k`, where the text takes `k - 1` of them. In the count for (100) Lean constructs a bijection between labeled infinite orbits meeting the finite set and the outgoing arrows of the chosen intervals. In the paper the same equality counts the last point of each interval.

## What is not formalized

- the introductory paragraphs that explain why a construction is difficult, in Sections 1.1, 5.1 and 7.1. One of them says that a path of `l` edges between two marks has `l + 1` sources for `l + 2` targets.
- the historical comparisons and attributions. In particular the proof of (10) uses the direct calculation modulo 5. It does not invoke the quaternion factorization theorem cited in §5.2.
- the figures, except for the numbers in Figure 1

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper4
lake env lean --run ../../../tools/check_lean_imports.lean Paper4
lake env lean --run ../../../tools/check_lean.lean Paper4 Paper1
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
