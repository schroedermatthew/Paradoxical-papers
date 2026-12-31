# Lean proofs for *Dynamical Comparison in Infinite Dimensions*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Read Theorem A(a) and (b)

[Theorem A(a)](Paper8/Polynomial.lean) permits a different polynomial degree for every bound on the number of generators. [GrowthBridge](Paper8/GrowthBridge.lean) shows that the finite-list formulation is equivalent to testing the corresponding subgroups. The proof splits according to whether every finitely generated subgroup of the kernel has a uniform bound on its orbit sizes, with the bound allowed to depend on that subgroup.

* In the bounded case, finitely many tables encode how the generators permute numbered orbits. The kernel of the action paired with the quotient map is removed, and the resulting projection has locally finite kernel.
* In the unbounded case, fix one finite generating set with arbitrarily large orbits. Its size fixes the growth exponent before the required number of disjoint translates is chosen. The lengths of the words producing them affect only the starting radius for the growth estimate.

The separate factorial-power calculation is used in §6.

[Theorem A(b)](Paper8/GreedyApply.lean) allows the tower subgroup and tower bound to depend on the finite test set. It also applies when there is an infinite normal subgroup with towers or when every finite set is contained in some infinite subgroup with towers. The proof gives comparison without a separate hypothesis on invariant probabilities.

For the closing sentence of Theorem A see [theoremA_index](Paper8/TheoremA.lean) and its [applications to (a) and (b)](Paper8/IndexApplications.lean). The conclusions `theoremA_a_index` and `theoremA_b_index` concern the whole acting group when a finite-index subgroup satisfies the respective condition. [ComparisonProperty](Paper8/IndexTransfer.lean) spells out the quantification over actions, targets and invariant measures. All these results use types in Lean’s universe `Type`.

## Read Lemma 3 and Theorem A(c)

[Theorem A(c)](Paper8/WreathComparison.lean) covers restricted permutational wreath products. The group with towers acts on the coordinate set. The lamp group is any countable group. The formal statement uses `ComparisonProperty` as defined above, with the whole space as source.

The two orbit conditions concern different spaces. For the kernel acting on the compact space, [the dichotomy](Paper8/NormalOrbits.lean) gives either a uniform finite orbit size or infinite orbits everywhere. The first case uses the point version of Lemma 1 with one extra label. The second uses [Lemma 3](Paper8/FiniteSets.lean). Its conjugation condition fixes a finite set of allowed conjugates before any list of lifts is specified. For each such list, one correction must work for all entries.

In the first proof in §5.2 the quotient acts on the **coordinate set** with infinite orbits. [The Hilbert space argument](Paper8/MoveOffHilbert.lean) moves two finite sets apart so that the lamps commute. The independent [coset argument](Paper8/MoveOff.lean) proves the same displacement statement. The stronger [arbitrary-orbit theorem](Paper8/AllOrbits.lean) uses [finitely many coordinate values](Paper8/WreathValues.lean) to bound all conjugates at once. The end of §5.2 gives this argument without displacement. The examples in §§10.1 and 11 use the stronger form with abelian lamps.

## Read Theorem A(d) and (e)

[Theorem 7](Paper8/SeriesSeven.lean) keeps track of a single alternative at each term of the series. Either comparison already holds for the chosen open set or every orbit of the term has the same finite size. With infinite orbits at a limit, a sufficiently long finite list of witnesses belongs to one earlier term. That list forces the strict inequality in Lemma 1.

[SeriesKernels](Paper8/SeriesKernels.lean) applies the center criterion for hypercentrality and the derived series for solvable groups of finite Prüfer rank. [SeriesAmbient](Paper8/SeriesAmbient.lean) treats the general series in A(e).

## Read Theorem B and Corollary 9

[Theorem B](Paper8/FiberTheorems.lean) has all three alternatives in one statement. For the second, [Lemma 8](Paper8/FiberLemma.lean) constructs the zero-dimensional models. [FiberDimensionBridge](Paper8/FiberDimensionBridge.lean) relates the dimension test to the covering definition. [Corollary 9](Paper8/FiberTheorems.lean) uses the local comparison conclusion on a compact source.

[ListOrder](Paper8/ListOrder.lean) proves the general clopen list implication and its iteration by retaining original moves on the given sources. Neither Theorem B nor Corollary 9 assumes a comparison theorem from the literature. The comparison property of the factor in Theorem B is a hypothesis of the statement.

## Read Theorem C

[Paper8.theoremC](Paper8/Comparison.lean) states that the minimum return-cover multiplicity is one for every nonempty open target, or it diverges uniformly as the diameter goes to zero. The conclusions are exclusive. In the first case, with towers, topological amenability and an infinite space, every nonempty open target admits comparison.

The formal statement uses [failure of the left Følner criterion](Paper8/LabelsExpansion.lean) for nonamenability, as in §9.1. There is no separate formal equivalence with invariant means here. [Towers.nonamenable](Paper8/Consequences.lean) derives this condition for every infinite group with towers. [LabelsDefs](Paper8/LabelsDefs.lean) takes the supremum over labels actually used by the finite return cover. The omitted fibers have size zero. The minimum is attained, and multiplicity one is equivalent to injectivity on a return cover.

The action uses Mathlib's `MulAction`, `ContinuousConstSMul` and `MulAction.IsMinimal`. The group is discrete, so continuity for each element suffices. [TowerDefs](Paper8/TowerDefs.lean) expresses topological amenability by continuous maps to nonnegative unit-mass vectors in ℓ¹ and a uniform bound on the sum of absolute coordinate differences after reindexing. `Compares` allows overlapping open sources and requires pairwise disjoint images inside the target. `Towers Q p` is equation (2). Infinitude of the quotient and positivity of the bound are separate hypotheses where used.

## Proof map

All names below are in `Paper8`.

| Passage | Formal result | Files |
| --- | --- | --- |
| §1, measure obstruction | `Compares.one_le_measure`, `noInvariantProbability_of_comparison`, `NoInvariantProbability.infinite` | [Invariant](Paper8/Invariant.lean) |
| §1.1, free group | `free_towers`, `free_nonamenable`, `no_single_tower` | [FreeTowers](Paper8/FreeTowers.lean), [Audit](Paper8/Audit.lean) |
| §1.1, nonamenability for an amenable action | `TopologicallyAmenable.noInvariant_iff`, `not_leftFolner_of_noInvariant`, `folner_hall`, `Tower.obstruction` | [Folner](Paper8/Folner.lean), [FolnerObstruction](Paper8/FolnerObstruction.lean), [FolnerHall](Paper8/FolnerHall.lean), [FolnerMass](Paper8/FolnerMass.lean) |
| §1.2, two isometries | `Covariant.isometry`, `Covariant.orthogonal`, `Covariant.pair` | [Covariant](Paper8/Covariant.lean) |
| §1.2, Theorem A and finite index | `Criterion`, `theoremA`, `theoremA_index`, `ComparisonProperty` | [TheoremA](Paper8/TheoremA.lean), [IndexTransfer](Paper8/IndexTransfer.lean) |
| §2, Lemma 1, both tests | `lemma1`, `lemma1_points`, `Greedy.Pieces` | [Greedy](Paper8/Greedy.lean), [definitions](Paper8/GreedyDefs.lean), [examples](Paper8/GreedyExamples.lean) |
| §2, preservation of the strict inequality | `Greedy.losses`, `Greedy.preserve`, `Greedy.step`, `Greedy.play` | [GreedyCount](Paper8/GreedyCount.lean), [GreedyStep](Paper8/GreedyStep.lean), [GreedyPlay](Paper8/GreedyPlay.lean) |
| §3, target and simultaneous families | `disjoint_translates`, `Towers.families` | [Translates](Paper8/Translates.lean), [TowerFamilies](Paper8/TowerFamilies.lean) |
| §3, mass bounds and disjoint destinations | `Tower.continuous_mass`, `Tower.move_estimate`, `Tower.tags`, `Tower.compress_labels`, `Tower.assemble` | [TowerMass](Paper8/TowerMass.lean), [TowerTags](Paper8/TowerTags.lean), [Tower](Paper8/Tower.lean), [TowerPieces](Paper8/TowerPieces.lean) |
| §3, the least tag can destroy openness | `LampLabels.least_tag_not_open` | [LampLabels](Paper8/LampLabels.lean) |
| §3, Proposition 2 | `proposition2`, `Edition.proposition2a`, `Edition.proposition2b` | [TowerLifts](Paper8/TowerLifts.lean), [PrintedConditions](Paper8/PrintedConditions.lean) |
| §4.1, subgroup towers | `SubgroupTowers`, `SubgroupCase.moves`, `SubgroupCase.cosets`, `SubgroupCase.sources`, `subgroup_count` | [Moves](Paper8/SubgroupMoves.lean), [right cosets](Paper8/SubgroupCosets.lean), [mass estimates](Paper8/SubgroupMass.lean), [count](Paper8/Subgroup.lean) |
| §4.1, Theorem A(b) | `compact_return`, `theoremA_b_of_greedy`, `theoremA_b` | [SubgroupFinish](Paper8/SubgroupFinish.lean), [GreedyApply](Paper8/GreedyApply.lean) |
| §4.2, locally finite kernel | `local_kernel_count`, `local_cover`, `theoremA_local`, `degree_zero_iff` | [LocalKernel](Paper8/LocalKernel.lean), [GreedyApply](Paper8/GreedyApply.lean), [UniformCovers](Paper8/UniformCovers.lean), [DegreeZero](Paper8/DegreeZero.lean) |
| §4.2, growth hypothesis | `PolyKernel.radius`, `polyKernel_iff_subgroupGrowth`, `wordBall.change_generators`, `PolyKernel.of_generators` | [GrowthDefs](Paper8/GrowthDefs.lean), [GrowthBridge](Paper8/GrowthBridge.lean) |
| §4.2, effective kernel | `PolyKernel.descend` | [EffectiveKernel](Paper8/EffectiveKernel.lean) |
| §4.2, uniformly bounded orbits | `OrbitFinite.word_codes`, `Effective.local_of_bounded_orbits`, `bounded_orbits_cover` | [OrbitFiniteDefs](Paper8/OrbitFiniteDefs.lean), [OrbitFinite](Paper8/OrbitFinite.lean), [Effective](Paper8/Effective.lean) |
| §4.2, arbitrarily large orbits | `unbounded_orbit`, `large_orbit_cover`, `growth_packing`, `translated_cover` | [OrbitChoice](Paper8/OrbitChoice.lean), [OrbitOpen](Paper8/OrbitOpen.lean), [GrowthPacking](Paper8/GrowthPacking.lean), [OrbitPacking](Paper8/OrbitPacking.lean) |
| §4.2, Theorem A(a) | `polynomial_covers`, `compare_uniform`, `theoremA_a` | [Polynomial](Paper8/Polynomial.lean), [UniformCovers](Paper8/UniformCovers.lean) |
| §4.2, nilpotent kernels | `Collect.uniform`, `nilpotent_growth`, `nilpotent_criterion` | [NilCollect](Paper8/NilCollect.lean), [NilReorder](Paper8/NilReorder.lean), [NilGrowth](Paper8/NilGrowth.lean), [TheoremA](Paper8/TheoremA.lean) |
| §4.3, dynamical hypotheses | `minimal_component`, `TopologicallyAmenable.subgroup`, `NoInvariantProbability.component` | [MinimalComponent](Paper8/MinimalComponent.lean), [RestrictAmenable](Paper8/RestrictAmenable.lean), [IndexMeasure](Paper8/IndexMeasure.lean) |
| §4.3, passing comparison up | `lift_component`, `finiteIndex_comparison`, `theoremA_a_index`, `theoremA_b_index` | [ComponentLift](Paper8/ComponentLift.lean), [IndexTransfer](Paper8/IndexTransfer.lean), [IndexApplications](Paper8/IndexApplications.lean) |
| §4.3, subgroups of arbitrary index | `Compares.of_subgroup`, `Compares.of_hom` | [ExampleRemarks](Paper8/ExampleRemarks.lean) |
| §4.2, separate finite-kernel proof | `repetitions_le_kernel`, `finite_kernel_single`, `theoremA_finite_kernel`, `theoremA_finite` | [FiniteKernel](Paper8/FiniteKernel.lean), [Consequences](Paper8/Consequences.lean) |
| §4.3, tower bounds | `Towers.restrict_index`, `Towers.extend_index`, `towers_finiteIndex_iff` | [TowerIndex](Paper8/TowerIndex.lean) |
| §5, normal subgroup orbits | `orbit_lt_closed`, `orbit_lt_invariant`, `normal_orbit_dichotomy` | [NormalOrbits](Paper8/NormalOrbits.lean) |
| §5, finite kernel orbits | `point_quotient_cover`, `finite_orbit_count`, `finite_orbit_cover` | [PointCover](Paper8/PointCover.lean), [FiniteOrbitCover](Paper8/FiniteOrbitCover.lean) |
| §5.1, condition and finite conjugacy classes | `FiniteConjugation`, `FiniteConjugation.of_finite_classes` | [FiniteConjugation](Paper8/FiniteConjugation.lean), [FiniteClasses](Paper8/FiniteClasses.lean) |
| §5.1, separated translates and point counts | `finite_neighborhood_disjoint`, `FiniteMoves.targets`, `FiniteMoves.sources`, `FiniteMoves.cover` | [FiniteNeighborhood](Paper8/FiniteNeighborhood.lean), [FiniteMoves](Paper8/FiniteMoves.lean) |
| §5.1, Lemma 3 | `lemma3`, `lemma3_of_infinite_orbits`, `comparison_of_finite_conjugation` | [FiniteSets](Paper8/FiniteSets.lean), [WreathComparison](Paper8/WreathComparison.lean) |
| §5.2, finite set displacement | `Displacement.zero_mem`, `move_off_hilbert`, `move_off` | [MoveOffHilbert](Paper8/MoveOffHilbert.lean), [MoveOff](Paper8/MoveOff.lean) |
| §5.2, lamps and the shift | `Wreath.kernel`, `Wreath.shift_apply`, `Wreath.disjoint_conjugate`, `Wreath.finiteConjugation` | [WreathDefs](Paper8/WreathDefs.lean), [Wreath](Paper8/Wreath.lean) |
| §5.2, Theorem A(c) | `theoremA_c`, `theoremA_c_regular`, `theoremA_c_index`, `FiniteConjugation.transport` | [WreathComparison](Paper8/WreathComparison.lean), [WreathTransport](Paper8/WreathTransport.lean) |
| §5.2, commuting lamps are unchanged by the conjugation | `LampLabels.unchanged` | [LampLabels](Paper8/LampLabels.lean) |
| Extension of A(c), arbitrary coordinate orbits | `Wreath.all_shifts`, `theoremA_c_all_orbits`, `theoremA_c_all_orbits_index`, `FixedLamp.singleton_fails` | [WreathValues](Paper8/WreathValues.lean), [AllOrbits](Paper8/AllOrbits.lean), [FixedCoordinate](Paper8/FixedCoordinate.lean) |
| §6.1, two sufficient conditions | `Edition.finite_layers`, `Edition.central` | [PrintedConditions](Paper8/PrintedConditions.lean) |
| §6, progression and bounded exponent | `one_direction`, `orbit_mod_multiples`, `lemma4_over`, `Edition.lemma4` | [AbelianDirection](Paper8/AbelianDirection.lean), [AbelianMultiples](Paper8/AbelianMultiples.lean), [LayerFour](Paper8/LayerFour.lean), [PrintedConditions](Paper8/PrintedConditions.lean) |
| §6.2, separated factorial powers and one lift per class | `power_dichotomy`, `Edition.lift_moves` | [GrowthOpen](Paper8/GrowthOpen.lean), [PrintedConditions](Paper8/PrintedConditions.lean) |
| §6.4, Lemma 5 | `Edition.lemma5`, `lemma5_conjugation` | [PrintedConditions](Paper8/PrintedConditions.lean), [AbelianBound](Paper8/AbelianBound.lean), [AbelianConjugation](Paper8/AbelianConjugation.lean) |
| §7.1, Proposition 6 | `Edition.proposition6`, `proposition6_over`, `Layer.successor`, `Layer.apply_count` | [LayerAbelian](Paper8/LayerAbelian.lean), [LayerSuccessor](Paper8/LayerSuccessor.lean), [LayerCriterion](Paper8/LayerCriterion.lean) |
| §7.2, finite base and finite kernel orbits | `Layer.readings`, `lemma3_over`, `Layer.lift_bound`, `Layer.finite_quotient` | [LayerGreedy](Paper8/LayerGreedy.lean), [LayerConjugation](Paper8/LayerConjugation.lean), [LayerSuccessor](Paper8/LayerSuccessor.lean), [LayerProjected](Paper8/LayerProjected.lean) |
| §7.2, orbit space and local sheets | `Orbit.action`, `Orbit.covering`, `orbit_charts`, `continuous_fiber_sum` | [OrbitSpace](Paper8/OrbitSpace.lean), [OrbitRemoval](Paper8/OrbitRemoval.lean), [OrbitCharts](Paper8/OrbitCharts.lean), [OrbitChartsSheets](Paper8/OrbitChartsSheets.lean) |
| §7.2, probabilities and error bounds | `TopologicallyAmenable.push`, `Orbit.avg_defect`, `Orbit.amenable`, `noInvariant_finite_factor` | [OrbitPush](Paper8/OrbitPush.lean), [OrbitAverage](Paper8/OrbitAverage.lean), [OrbitAmenable](Paper8/OrbitAmenable.lean), [OrbitLiftMeasure](Paper8/OrbitLiftMeasure.lean) |
| §7.2, lifting the measure and its integral formula | `lift_invariant_probability`, `noInvariant_of_continuous_fiber_sums` | [OrbitLiftProbability](Paper8/OrbitLiftProbability.lean), [OrbitLiftSum](Paper8/OrbitLiftSum.lean) |
| §7.2, comparison via the quotient | `factor_minimal`, `lift_comparison_one_fiber`, `lift_comparison_finite`, `Orbit.removal` | [OrbitLift](Paper8/OrbitLift.lean), [OrbitRemoval](Paper8/OrbitRemoval.lean) |
| §7.3, first infinite orbits at a limit | `Layer.large_finite`, `Series.limit`, `Series.capture` | [LayerFinite](Paper8/LayerFinite.lean), [SeriesLimit](Paper8/SeriesLimit.lean), [SeriesSeven](Paper8/SeriesSeven.lean) |
| §7.4, Theorem 7 | `HasSeries`, `FirstStep`, `RankStep`, `Series.through`, `theorem7_first`, `theorem7_second` | [SeriesStep](Paper8/SeriesStep.lean), [SeriesSeven](Paper8/SeriesSeven.lean) |
| §§1.2 and 7.4, the printed series with a countable index | `OrdinalSeries.from_printed_series`, `OrdinalSeries.theorem7_first`, `OrdinalSeries.theorem7_second` | [OrdinalSeries](Paper8/OrdinalSeries.lean) |
| §7.4, hypercentral kernels | `Hypercentral.upper_top_iff`, `Hypercentral.countable_height`, `hypercentral_chain` | [RankOrdinal](Paper8/RankOrdinal.lean), [RankHyper](Paper8/RankHyper.lean) |
| §7.4, solvable kernels | `PruferBound.factor`, `solvable_chain`, `comparison_solvable` | [RankFactor](Paper8/RankFactor.lean), [RankChain](Paper8/RankChain.lean), [SeriesKernels](Paper8/SeriesKernels.lean) |
| §7.4, Theorem A(d)–(e) | `theoremA_d`, `theoremA_d_index`, `theoremA_e`, `theoremA_e_index`, `AmbientOrbits.descend` | [SeriesKernels](Paper8/SeriesKernels.lean), [SeriesAmbient](Paper8/SeriesAmbient.lean) |
| §7.4, no uniform degree for two generators | `Jordan.kernel_example`, `Jordan.exact_class`, `Jordan.onto_surjective`, `Jordan.failure_of_growth` | [RankExampleFamily](Paper8/RankExampleFamily.lean), [RankExampleGrid](Paper8/RankExampleGrid.lean), [RankExampleStatements](Paper8/RankExampleStatements.lean) |
| §8, Theorem B | `theoremB`, `theoremB_1`, `theoremB_2`, `theoremB_3`, `theoremB_finite_dimensional_fiber` | [FiberTheorems](Paper8/FiberTheorems.lean), [FiberStabilizer](Paper8/FiberStabilizer.lean), [FiberEquicontinuous](Paper8/FiberEquicontinuous.lean) |
| §8.2, stabilizer criterion | `StabilizerBound.of_local`, `StabilizerBound.of_growth` | [FiberBound](Paper8/FiberBound.lean) |
| §8.3, Lemma 8 | `Fiber.dimLE_iff`, `lemma8` | [FiberDimensionBridge](Paper8/FiberDimensionBridge.lean), [FiberLemma](Paper8/FiberLemma.lean) |
| §8.4, arbitrary clopen source lists | `Fiber.PacksOn.select`, `Fiber.PacksOn.reduce` | [ListOrder](Paper8/ListOrder.lean), [FiberSelect](Paper8/FiberSelect.lean) |
| §§8.4–8.6, comparison on models | `Fiber.clopen_comparison`, `Fiber.minimal_comparison` | [FiberClopen](Paper8/FiberClopen.lean), [FiberMinimalComparison](Paper8/FiberMinimalComparison.lean) |
| §8.6, Corollary 9 and final remark | `corollary9`, `Fiber.DimLE.return_cover`, `Fiber.CountableDim.finite`, `Fiber.countableDim_iff_finite` | [FiberTheorems](Paper8/FiberTheorems.lean), [FiberFiniteDimension](Paper8/FiberFiniteDimension.lean) |
| §9.1, expansion | `expansion_of_not_leftFolner`, `Towers.expansion` | [LabelsExpansion](Paper8/LabelsExpansion.lean), [TowerExpansion](Paper8/TowerExpansion.lean) |
| §9.2, remove repeated labels | `mπ_attained`, `mπ_one_iff`, `choose_distinct`, `relabel`, `correct_lifts`, `remove_repetitions` | [LabelsDefs](Paper8/LabelsDefs.lean), [LabelsHall](Paper8/LabelsHall.lean), [Labels](Paper8/Labels.lean) |
| §1.2 and §9, Theorem C | `theoremC_dichotomy`, `theoremC_exclusive`, `tower_comparison`, `comparison_of_single`, `theoremC` | [Labels](Paper8/Labels.lean), [Tower](Paper8/Tower.lean), [Comparison](Paper8/Comparison.lean) |
| §10.1, tree boundary and fixed ends | `Plane.freeEquiv`, `Ends.boundary`, `Ends.boundary_equivariant`, `Ends.fixed_words_ncard` | [ExampleFree](Paper8/ExampleFree.lean), [ExampleWords](Paper8/ExampleWords.lean), [ExampleFixedWords](Paper8/ExampleFixedWords.lean) |
| §10.1, sharp arc formula | `Rotate.arc_formula`, `Plane.regular_example` | [ExampleCircle](Paper8/ExampleCircle.lean), [ExampleActions](Paper8/ExampleActions.lean) |
| §1.2, four rotations for an arc of length 1/3 | `OrdinalSeries.third_arc` | [OrdinalSeries](Paper8/OrdinalSeries.lean) |
| §10.1, the unmatched fraction is at most the word length divided by the list length | `Ends.word_cost` | [ExampleWalk](Paper8/ExampleWalk.lean) |
| §10.2, from the Følner test to an almost invariant probability | `NormalSamples.sample_of_leftFolner`, `NormalSamples.finite_normal_of_leftFolner` | [NormalSamples](Paper8/NormalSamples.lean) |
| §10.2, other quotients and subgroups | `finite_amenable_normal`, `Plane.every_quotient`, `Plane.regular_not_subgroup` | [ExampleNormal](Paper8/ExampleNormal.lean), [ExampleQuotient](Paper8/ExampleQuotient.lean), [ExampleRegularSubgroup](Paper8/ExampleRegularSubgroup.lean) |
| §10.3, the four parts and their witnesses | `Plane.parts`, `Plane.witnesses`, `Plane.faithful` | [ExampleFree](Paper8/ExampleFree.lean) |
| §10.3, both kernels and the normal series in the second | `Dyadic.first_kernel`, `Dyadic.second_kernel`, `leftFolner_of_solvable`, `Dyadic.second_series` | [ExampleRemarks](Paper8/ExampleRemarks.lean) |
| §10.3, both examples and finite-index exclusions | `Dyadic.first_example`, `Dyadic.second_example` | [RankExampleStatements](Paper8/RankExampleStatements.lean), [RankExamples](Paper8/RankExamples.lean) |
| §10.4, simultaneous density | `Solenoid.torus_dense`, `Solenoid.dense_product`, `Solenoid.pi_parameters` | [SolenoidFourier](Paper8/SolenoidFourier.lean), [SolenoidDense](Paper8/SolenoidDense.lean), [SolenoidParameters](Paper8/SolenoidParameters.lean) |
| §10.4, affine maps and solenoid actions | `Solenoid.affine_fixed`, `Solenoid.first_properties`, `Solenoid.second_properties` | [SolenoidEmbedding](Paper8/SolenoidEmbedding.lean), [SolenoidFirst](Paper8/SolenoidFirst.lean), [SolenoidSecond](Paper8/SolenoidSecond.lean) |
| §10.4, faithful actions | `Solenoid.first_faithful`, `Solenoid.second_faithful` | [ExampleRemarks](Paper8/ExampleRemarks.lean) |
| §§10–11, closed cubes in the spaces and in single fibers | `circle_cubes`, `Solenoid.first_cubes`, `Solenoid.second_cubes`, `Cubes.fiber`, `Solenoid.first_fiber`, `Solenoid.second_fiber` | [SolenoidCubes](Paper8/SolenoidCubes.lean), [ExampleRemarks](Paper8/ExampleRemarks.lean) |
| §11, the two groupings of the product | `Plane.lattice_regroup`, `Plane.product`, `Plane.first_product` | [ExampleRemarks](Paper8/ExampleRemarks.lean) |
| §11, comparison passes from the smaller group to the larger | `Plane.comparison_by_inclusion` | [ExampleRemarks](Paper8/ExampleRemarks.lean) |
| §11, Proposition 10 and the subgroup inclusion | `Plane.proposition10`, `Plane.restricted_action`, `Plane.restricted_label` | [ExampleActions](Paper8/ExampleActions.lean), [ExampleRestriction](Paper8/ExampleRestriction.lean) |
| §§11.1–11.3, the two multiplicities | `Plane.proposition10_labels`, `Plane.multiplicity_one` | [ExampleProposition](Paper8/ExampleProposition.lean), [ExamplePlane](Paper8/ExamplePlane.lean), [ExampleDigits](Paper8/ExampleDigits.lean), [ExampleTranslated](Paper8/ExampleTranslated.lean) |

## Examples and scope

[Proposition 10](Paper8/ExampleActions.lean) gives the two actions on one space. [ExampleRestriction](Paper8/ExampleRestriction.lean) checks the inclusion, the restricted action and equality of the quotient labels. [RankExampleStatements](Paper8/RankExampleStatements.lean) excludes both earlier criteria for the two groups and all their finite-index subgroups.

### Differences from the text

* The first part of the paper uses a left action, and the mass calculation pulls subsets of the quotient back to the group. The order of taking inverse images is fixed by (1). Cover shrinking, finite Hall matching and the Hilbert space minimizer are standard library steps. The auxiliary action in §2 tests the current remainder, including the later tests on pairs.
* Finite lists may be finite sets, finite types or indices beginning at zero. The proof of Proposition 2 uses only coverage or nonempty interior where the paper supplies compact sets. The finite-index transfer counts left cosets in the measure average and uses right cosets for subgroup amenability. All groups and spaces live in `Type`. A well-ordered type represents the normal series. [OrdinalSeries](Paper8/OrdinalSeries.lean) passes from the printed series to this one. The rational rank formulation has its own bridge.
* The stabilizer constant may be rounded up to an integer. A clopen list packing is represented by locally constant labels and moves. Compactness supplies finitely many clopen pieces. The whole-source construction, the extension to clopen sources and the descent to the set of points whose whole fiber lies in a piece are all checked.
* The examples use the equivalent arrow model of infinite reduced words. Integer lamps are written multiplicatively in the group and additively in the formulas. The two presentations of the affine product use the displayed common multiplication law. The restriction is checked explicitly. The geometric claims construct closed embeddings of finite cubes of every dimension, taking the dimension of Euclidean cubes as background.
* [Covariant](Paper8/Covariant.lean) proves the partition and the identities for a unital representation of the real functions with self-adjoint images, the isometry relation and covariance. These are defining relations in the application. No construction of the reduced crossed product or general operator-algebra theory is included. The paper uses the left Følner test as the definition of group amenability. The invariant-mean characterization, external literature statements, historical attributions and the open questions in §12 are outside the proof.
* Extra results include the [finite-kernel shortcut](Paper8/FiniteKernel.lean), the [coset proof of displacement](Paper8/MoveOff.lean) and [fixed-coordinate tests](Paper8/FixedCoordinate.lean). Theorem A uses the direct orbit argument in (a) and the Hilbert space argument in (c). The independent orbit quotient proof in §7.2 is checked separately from the induction.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper8
lake env lean --run ../../../tools/check_lean_imports.lean Paper8
lake env lean --run ../../../tools/check_lean.lean Paper8
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
