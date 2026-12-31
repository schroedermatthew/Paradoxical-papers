# Lean proofs for *Comparison and Orbit Equivalence for Actions of Amenable Groups*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Read Theorem C

[Paper9.theoremC](Paper9/Classification.lean) states `List.TFAE [Binary G, LocalTest G, CentralPruefer G, Universal G]`. For every countable group the following are equivalent.

1. The binary shift is continuously hyperfinite.
2. A finite-class partial orbit equivalence relation on the binary shift has clopen tests for every group element and contains the pair of constant-one configurations.
3. A central subgroup of finite index is isomorphic to a finite product of Prüfer groups.
4. Every continuous action on a zero-dimensional second countable Hausdorff space is continuously hyperfinite.

The group acts on the left. In [ShiftDefs](Paper9/ShiftDefs.lean), `FiniteClopen` encodes a partial relation by symmetry and transitivity. These imply reflexivity on the field, the set of points related to themselves. Its field is clopen by the identity test. [Binary](Paper9/Binary.lean) allows such partial relations at each stage. The construction in the forward direction of [universal_exhaustion](Paper9/Partitions.lean) gives full equivalence relations. Continuity of each group element is sufficient since the group is discrete.

[ConcreteEquiv](Paper9/ConcreteEquiv.lean) identifies the cyclic-generator presentation with the actual groups of complex roots of unity of prime-power order. The index set is finite, so the product is the direct sum. It may be empty. The theorem therefore also covers finite groups. The proof works in Lean's universe `Type` for the groups and spaces.

## Proof map

All names below are in `Paper9`.

| Passage | Formal result | Files |
| --- | --- | --- |
| §1, A and B on quotient types | `Cut.Types.theoremA`, `Cut.Types.theoremBa`, `Printed.theoremBb` | [TypeTheorems](Paper9/TypeTheorems.lean), [GTypeFinal](Paper9/GTypeFinal.lean) |
| Abstract and §5.1, finite coordinate tests | `clopen_iff_finite_coordinates`, `binary_finite_tests` | [BinaryTests](Paper9/BinaryTests.lean) |
| §1.3, F and G, inclusions and freeness | `Printed.local_product`, `Printed.central_product`, `Printed.local_central`, `Printed.local_abelian_product`, `Printed.free_first` | [PrintedRemarks](Paper9/PrintedRemarks.lean) |
| §1.3, G and the stabilizer example | `Printed.Gb_finite_factor`, `Printed.Gb_poly`, `Printed.Gc_abelian`, `Printed.both_families` | [PrintedFamilies](Paper9/PrintedFamilies.lean) |
| Printed hypotheses in A, B(a) and H | `Printed.theoremA`, `Printed.theoremBa`, `Printed.theoremH_weiss` | [PrintedCases](Paper9/PrintedCases.lean) |
| §1, A and B(a) | `theoremA`, `theoremBa` | [CutTheorems](Paper9/CutTheorems.lean) |
| §1, B(b), actual groupoid arrows | `theoremBb'`, `Cut.Etale.arrow_iff`, `Cut.Etale.ArrowPacking.bisection` | [CoverFinal](Paper9/CoverFinal.lean), [CoverDeck](Paper9/CoverDeck.lean), [CoverPack](Paper9/CoverPack.lean), [CoverPackPieces](Paper9/CoverPackPieces.lean) |
| §1, D | `theoremD_AF`, `theoremD` | [AFLocallyFinite](Paper9/AFLocallyFinite.lean), [AFTheoremD](Paper9/AFTheoremD.lean) |
| §1, E | `theoremE'`, `theoremE_forward` | [TowerFinal](Paper9/TowerFinal.lean), [TowerCriterion](Paper9/TowerCriterion.lean) |
| §1, F(a–c) | `theoremFa'`, `theoremFb'`, `theoremFc'` | [DimFinish](Paper9/DimFinish.lean) |
| §1, G(a) and special cases | `theoremGa'`, `theoremGa_poly'`, `theoremGa_abelian'` | [DimFinish](Paper9/DimFinish.lean) |
| §1, G(b,c) | `theoremGb'`, `theoremGc'` | [OrbitGFinish](Paper9/OrbitGFinish.lean) |
| §1, H and the conditional implication | `theoremH`, `theoremH_weiss` | [WorldFinal](Paper9/WorldFinal.lean), [WorldForward](Paper9/WorldForward.lean), [WorldTails](Paper9/WorldTails.lean) |
| H(1), null fixed sets and trivial stabilizers almost everywhere | `Edition.free_test` | [SupportingClaims](Paper9/SupportingClaims.lean) |
| §2.1, bijective packing, sum and copies | `Cut.Types.mk_eq`, `Cut.Types.mk_add`, `Cut.Types.mk_rows`, `Cut.Types.mk_le` | [TypeStacks](Paper9/TypeStacks.lean), [TypeSum](Paper9/TypeSum.lean), [TypeMonoid](Paper9/TypeMonoid.lean) |
| §2.1, algebraic order | `Cut.Types.le_iff_add`, `Cut.Types.add_mono`, `Cut.Types.common` | [TypeOrder](Paper9/TypeOrder.lean), [TypeSlices](Paper9/TypeSlices.lean) |
| §2.1, conversion on a common stack | `Cut.Types.packs_iff`, `Cut.Types.eq_iff`, `Cut.Types.clopen_iff`, `Cut.Types.clopen_eq_iff` | [TypeCharts](Paper9/TypeCharts.lean), [TypeComparison](Paper9/TypeComparison.lean), [TypeClopen](Paper9/TypeClopen.lean) |
| §2.4, Proposition 3 on types and its contrapositive | `Cut.Types.proposition3_borel`, `Cut.Types.proposition3_clopen`, `Cut.Types.failure_witness` | [TypeTheorems](Paper9/TypeTheorems.lean) |
| §§2–3, empty sets and a one-point action | `Cut.Types.empty_type`, `Cut.Types.point_borel`, `Cut.Types.point_clopen`, `Cut.Types.point_three`, `Cut.Types.two_not_one` | [TypeExamples](Paper9/TypeExamples.lean) |
| §2.1, admissible image and complement | `Cut.Chart.filled_admissible`, `Cut.Chart.onto_filled`, `Cut.packing_iff_remainder` | [CutRemainder](Paper9/CutRemainder.lean) |
| §§2–3, printed Borel and clopen cases | `Printed.no_rows`, `Printed.lemma1`, `Printed.lemma2`, `Printed.proposition3`, `Printed.lemma4` | [PrintedCases](Paper9/PrintedCases.lean) |
| §2, Lemma 1 | `Cut.lemma1`, `Cut.Law.reserve` | [CutReserve](Paper9/CutReserve.lean), [CutTransfer](Paper9/CutTransfer.lean) |
| §2, Lemma 2 | `Cut.lemma2`, `Cut.Law.few` | [CutFew](Paper9/CutFew.lean), [CutTransfer](Paper9/CutTransfer.lean) |
| §2, Proposition 3 | `Cut.proposition3`, `Cut.Law.proposition3` | [CutProposition](Paper9/CutProposition.lean), [CutTransfer](Paper9/CutTransfer.lean) |
| §3, Lemma 4 and the four-to-three example | `Cut.lemma4`, `Cut.four_three`, `Cut.word_bound` | [CutSelect](Paper9/CutSelect.lean), [CutChecks](Paper9/CutChecks.lean), [CutMotion](Paper9/CutMotion.lean) |
| §3.1, variable parameters, projected motions and the bound 3,025 | `Cut.short_parameters`, `Cut.budget_eq`, `Cut.word_bound_with`, `Cut.stack_word_bound`, `Cut.four_three_word_bound`, `Cut.WordChecks.nonempty_word` | [CutShortCombine](Paper9/CutShortCombine.lean), [CutMotion](Paper9/CutMotion.lean), [CutWordChecks](Paper9/CutWordChecks.lean) |
| §3.2, normalized Reiter tests | `Cut.Etale.finite_range_section`, `Cut.Etale.greatest_variation`, `Cut.Etale.reiterFunction_iff`, `Cut.Etale.topAmenable_iff_l1` | [ReiterVariation](Paper9/ReiterVariation.lean) |
| §3.2, compact open bisections and representatives | `Cut.Etale.ample_iff`, `Cut.Etale.locallyCompact_ample_iff`, `Cut.Etale.common_units`, `Cut.Etale.bijective_iff` | [GTypeAmple](Paper9/GTypeAmple.lean), [GTypeSheets](Paper9/GTypeSheets.lean), [GTypePacking](Paper9/GTypePacking.lean), [GTypeFinal](Paper9/GTypeFinal.lean) |
| §3.2, reading and recovering a finite partition into bisections | `Cut.Etale.Charts.to_arrow`, `Cut.Etale.ArrowPacking.to_charts`, `Cut.Etale.units_eq_charts`, `Cut.Etale.units_le_charts` | [GTypeCharts](Paper9/GTypeCharts.lean) |
| §3.2, groupoid type operations | `Cut.Etale.units_eq`, `Cut.Etale.units_add`, `Cut.Etale.units_nsmul`, `Cut.Etale.units_le`, `Cut.Etale.units_algebraic` | [GTypeUnits](Paper9/GTypeUnits.lean), [GTypeFinal](Paper9/GTypeFinal.lean) |
| §3.2, two isotropy arrows on one unit | `Cut.Etale.ReiterChecks.uniform`, `Cut.Etale.ReiterChecks.sharp`, `Cut.Etale.ReiterChecks.fails_below_one`, `Cut.Etale.ReiterChecks.comparison`, `Cut.Etale.ReiterChecks.no_double` | [ReiterChecks](Paper9/ReiterChecks.lean), [GTypeExample](Paper9/GTypeExample.lean) |
| §3, transfer from full bisections | `theoremBb`, `Cut.Etale.cover`, `Cut.Etale.reiter` | [CutGroupoid](Paper9/CutGroupoid.lean), [EtaleCover](Paper9/EtaleCover.lean), [CoverReiter](Paper9/CoverReiter.lean) |
| §4.1, a finite group acting on a locally compact space | `Germ.subgroup`, `Edition.finite_proper` | [AFLocallyFinite](Paper9/AFLocallyFinite.lean), [SupportingClaims](Paper9/SupportingClaims.lean) |
| §4, Lemma 5(a–d) | `Germ.lemma5`, `Germ.TameInput.tame` | [GermResults](Paper9/GermResults.lean), [GermInput](Paper9/GermInput.lean), [GermRestrictions](Paper9/GermRestrictions.lean), [GermProper](Paper9/GermProper.lean), [GermCard](Paper9/GermCard.lean), [GermOpen](Paper9/GermOpen.lean) |
| §4.2, partial representatives and atlases | `Germ.T3.swap_germ`, `Germ.PartialGerms.link`, `Germ.Atlas.representatives`, `Germ.lemma6_partial` | [GermRestrictions](Paper9/GermRestrictions.lean), [GermRepresentatives](Paper9/GermRepresentatives.lean) |
| §4, Lemma 6, including countability | `Germ.lemma6'`, `Germ.common`, `Germ.chart_cover` | [MainStatements](Paper9/MainStatements.lean), [GermCommon](Paper9/GermCommon.lean), [GermSwap](Paper9/GermSwap.lean) |
| §4, Proposition 7(a,b) | `Germ.proposition7a`, `Germ.proposition7b` | [GermResults](Paper9/GermResults.lean), [GermCommon](Paper9/GermCommon.lean), [GermConjugacy](Paper9/GermConjugacy.lean) |
| §4, Proposition 8 and Theorem 9 | `Germ.proposition8`, `theorem9` | [GermUnion](Paper9/GermUnion.lean), [AFRealization](Paper9/AFRealization.lean) |
| §4, Lemma 6 and Proposition 7(a) with countably many compact open charts | `Edition.lemma6`, `Edition.proposition7a`, `Edition.compact_charts` | [PrintedExtensions](Paper9/PrintedExtensions.lean), [SupportingClaims](Paper9/SupportingClaims.lean) |
| §4, Proposition 8 with the common germ system, Theorem 9 with minimality | `Edition.proposition8`, `Edition.theorem9` | [PrintedExtensions](Paper9/PrintedExtensions.lean) |
| §4, finite clopen level presentation | `aftower_iff_levels`, `AFTower.compatible`, `IsAF.levels` | [AFLevelsIff](Paper9/AFLevelsIff.lean), [AFLevels](Paper9/AFLevels.lean), [AFLevelsSheets](Paper9/AFLevelsSheets.lean) |
| §4, compatible germs on an AF union and §11, Question 3 | `IsAF.germs`, `single_germs` | [AFUnionGerms](Paper9/AFUnionGerms.lean) |
| §4, converse after D | `theoremD_converse` | [AFConverse](Paper9/AFConverse.lean), [AFConverseAbsorb](Paper9/AFConverseAbsorb.lean), [AFConverseHome](Paper9/AFConverseHome.lean) |
| §4, fair binary cylinders | `AFFlip.cylinder_translate`, `AFFlip.cylinder_equal_mass`, `AFFlip.cylinder_mass` | [AFFlipCylinders](Paper9/AFFlipCylinders.lean) |
| §4, positive-measure fixed set | `AFFlip.example4`, `AFFlip.witness` | [AFFlipExample](Paper9/AFFlipExample.lean), [AFFlipMeasure](Paper9/AFFlipMeasure.lean) |
| §§1, 4, uncountably many stabilizers | `AFFlip.example4_stabilizers`, `AFFlip.stabilizer_injective`, `AFFlip.many_stabilizers` | [AFFlipStabilizers](Paper9/AFFlipStabilizers.lean) |
| §1.2, Theorem C | `theoremC`, `binary_iff_central`, `kang_jackson_counterexample` | [Classification](Paper9/Classification.lean), [Dynamics](Paper9/Dynamics.lean) |
| §5.1, proper subgroups and cutoff formula | `PrueferLevels.proper_subgroup`, `PrueferLevels.cutoff_class`, `PrueferLevels.constant_class`, `PrueferLevels.shift_test`, `IsPruefer.binary` | [DirectLevels](Paper9/DirectLevels.lean), [Direct](Paper9/Direct.lean) |
| §5.2, Lemma 10 | `Shift.locally_finite`, `Shift.generic_point`, `lemma10` | [Marked configurations](Paper9/ShiftLocal.lean), [cosets](Paper9/ShiftCosets.lean), [extensions](Paper9/ShiftConfigs.lean), [Baire argument](Paper9/Shift.lean) |
| §5.3, Lemma 11, descending chains and center | `ConditionI.stationary`, `ConditionI.bounded_subgroups`, `center_finiteIndex` | [Isolation](Paper9/Isolation.lean) |
| §5.3, structure of the center | `divisible_core`, `decompose_divisible`, `abelian_decomposition`, `central_pruefer` | [Definitions](Paper9/PrimaryDefs.lean), [core](Paper9/PrimaryCore.lean), [roots](Paper9/PrimaryTower.lean), [factors](Paper9/PrimaryFactor.lean), [products](Paper9/PrimaryProduct.lean), [decomposition](Paper9/PrimaryForward.lean) |
| §5.3, converse | `PrueferProduct.properties`, `ConditionI.extension`, `finiteIndex_local`, `central_finiteIndex`, `lemma11` | [Primary](Paper9/Primary.lean), [Extension](Paper9/Extension.lean), [FiniteIndex](Paper9/FiniteIndex.lean), [Dynamics](Paper9/Dynamics.lean), [Classification](Paper9/Classification.lean) |
| §5.3, examples | `isPruefer`, `pruefer_times_finite`, `lamps_fail`, `inverted_pruefer_fails` | [Concrete](Paper9/Concrete.lean), [Examples](Paper9/Examples.lean) |
| §5.4, equations (8)–(10) | `ProductData.consistency`, `ProductData.R_equiv`, `ProductData.R_test`, `ProductData.R_clopen`, `ProductData.exhaustion` | [ProductsDefs](Paper9/ProductsDefs.lean), [ProductsConsistency](Paper9/ProductsConsistency.lean), [ProductsEquiv](Paper9/ProductsEquiv.lean), [ProductsClopen](Paper9/ProductsClopen.lean), [Products](Paper9/Products.lean) |
| §5.4, inputs to the exhaustion | `detect_motion`, `ProductData.eventual_fix`, `finite_partitions`, `universal_exhaustion` | [Detection](Paper9/Detection.lean), [Partitions](Paper9/Partitions.lean) |
| §6, Lemmas 12–13 and Proposition 14 | `Absorb.lemma12_full`, `Absorb.lemma12`, `Absorb.Split.outside`, `Absorb.Split.join`, `Absorb.lemma13`, `Absorb.proposition14` | [AbsorbSplit](Paper9/AbsorbSplit.lean) |
| §6, Lemma 12 with agreement of germs, Proposition 14 with minimality | `Edition.lemma12`, `Edition.proposition14` | [PrintedExtensions](Paper9/PrintedExtensions.lean) |
| §6, Theorem 15 and Lemma 16 | `Absorb.theorem15`, `Absorb.lemma16` | [AbsorbExtension](Paper9/AbsorbExtension.lean), [AbsorbCollect](Paper9/AbsorbCollect.lean) |
| §7, Lemmas 17–18 | `Tower.lemma17`, `lemma18'` | [SweepCapture](Paper9/SweepCapture.lean), [TowerStatements](Paper9/TowerStatements.lean), [TowerExtend](Paper9/TowerExtend.lean) |
| §7, Lemma 19 without (B) | `Tower.lemma19_general` | [TowerNoBoundary](Paper9/TowerNoBoundary.lean) |
| §7, Lemmas 18 and 19 with agreement of germs | `Edition.lemma18`, `Edition.lemma19` | [PrintedExtensions](Paper9/PrintedExtensions.lean) |
| §7.2, any locally constant quota that is constant on classes | `Edition.arbitrary_quota` | [SupportingClaims](Paper9/SupportingClaims.lean) |
| §7, Proposition 20 | `proposition20'` | [TowerStatements](Paper9/TowerStatements.lean), [TowerExceptional](Paper9/TowerExceptional.lean) |
| §8, Lemma 21 | `lemma21` | [EmbedCode](Paper9/EmbedCode.lean) |
| §8, Theorem 22 | `theorem22` | [DimFinish](Paper9/DimFinish.lean), [DimRise](Paper9/DimRise.lean), [DimStages](Paper9/DimStages.lean) |
| §8, Proposition 23 and Corollary 24 | `proposition23'`, `corollary24'`, `Embed.proposition23`, `corollary24` | [MainStatements](Paper9/MainStatements.lean), [EmbedProp23](Paper9/EmbedProp23.lean), [EmbedSelect](Paper9/EmbedSelect.lean) |
| §§8, 11, free binary lamplighter actions | `LampInterval.lamp_boxes`, `LampInterval.finitely_generated`, `LampInterval.amenable`, `LampInterval.free_dimension`, `LampInterval.property_q`, `free_lamplighter` | [LampInterval](Paper9/LampInterval.lean), [LampStrips](Paper9/LampStrips.lean), [LampFree](Paper9/LampFree.lean) |
| §8, Lemma 25 | `lemma25'`, `lemma25a`, `lemma25b`, `lemma25c` | [StabilizerExactCases](Paper9/StabilizerExactCases.lean), [StabilizerExactMaps](Paper9/StabilizerExactMaps.lean), [StabilizerGlue](Paper9/StabilizerGlue.lean) |
| §8, Lemmas 26 and 27 | `lemma26`, `lemma27`, `Embed.Moves.no_path` | [StabilizerResults](Paper9/StabilizerResults.lean), [EmbedRigid](Paper9/EmbedRigid.lean), [StabilizerPriority](Paper9/StabilizerPriority.lean) |
| §8, Lemma 28 | `lemma28` | [StabilizerBoundary](Paper9/StabilizerBoundary.lean) |
| §9, Lemma 29 with real tolerance | `OrbitG.lemma29_real` | [OrbitGStatements](Paper9/OrbitGStatements.lean), [OrbitGUniform](Paper9/OrbitGUniform.lean) |
| §9.2, disjoint graphs from a closed relation with a finite cover | `Edition.make_graphs` | [SupportingClaims](Paper9/SupportingClaims.lean) |
| §9, Lemma 30(a,b) | `OrbitG.lemma30a`, `OrbitG.lemma30b` | [OrbitGSelect](Paper9/OrbitGSelect.lean), [OrbitGPull](Paper9/OrbitGPull.lean) |
| §9.3, sequential test (C3) | `OrbitG.near_iff_sequences` | [NearSequences](Paper9/NearSequences.lean) |
| §9, Proposition 31 and Corollary 32 | `OrbitG.proposition31N`, `OrbitG.corollary32N` | [OrbitGCondition](Paper9/OrbitGCondition.lean), [OrbitGExceptional](Paper9/OrbitGExceptional.lean) |
| §9, Lemma 33(a–c) | `OrbitG.lemma33a`, `OrbitG.lemma33b`, `lemma33c'` | [TowerStatements](Paper9/TowerStatements.lean), [StabilizerResults](Paper9/StabilizerResults.lean), [OrbitGRadical](Paper9/OrbitGRadical.lean), [OrbitGStabilizer](Paper9/OrbitGStabilizer.lean) |
| §9, finite-torsion variant | `OrbitG.finite_torsion'` | [OrbitGStatements](Paper9/OrbitGStatements.lean) |
| §9, product example and condition (N) | `OrbitG.Product.example95'`, `OrbitG.free_condition`, `OrbitG.locally_finite_condition` | [OrbitGProductExample](Paper9/OrbitGProductExample.lean), [OrbitGConditionCases](Paper9/OrbitGConditionCases.lean) |
| §9, Proposition 34 and the lamplighter example | `proposition34`, `proposition34_local'`, `Bits.example34'` | [BitProposition](Paper9/BitProposition.lean), [BitExampleBase](Paper9/BitExampleBase.lean), [BitExample](Paper9/BitExample.lean), [OrbitGProductExample](Paper9/OrbitGProductExample.lean) |
| §10, universal action and Borel approximants | `UniversalCase.forward`, `UniversalCase.reverse`, `UniversalCase.borel`, `UniversalCase.tails` | [WorldForward](Paper9/WorldForward.lean), [WorldFinal](Paper9/WorldFinal.lean), [WorldTails](Paper9/WorldTails.lean) |
| §11, Questions 1–3 | `Printed.small_boundary`, `Printed.direct_product`, `Printed.locally_finite_germs` | [PrintedRemarks](Paper9/PrintedRemarks.lean) |

## Scope and bookkeeping

* The formalization works in universe `Type`. A discrete group action is encoded by the action together with continuity or measurability for each group element. The convention for group amenability is the left Følner condition [used in Paper 8](../../infinite-comparison/lean/README.md). A Cantor space carries a compatible metric and is nonempty, compact, perfect and totally disconnected. Where measures occur the measurable sets are the Borel sets.
* In §§2–3 [TypeStacks](Paper9/TypeStacks.lean) allows a finite cover by charts of a single function. [TypeCharts](Paper9/TypeCharts.lean) refines it into a partition by testing membership in each piece and choosing one passing chart. [TypeMonoid](Paper9/TypeMonoid.lean) takes the quotient by bijective packing. A change of sheet extends to a transposition on the common stack. The induced order is the algebraic preorder. The proofs do not require cancellation or antisymmetry.
* For B(b), [EtaleFull](Paper9/EtaleFull.lean) records multiplication on composable pairs, using total functions whose other values never enter the laws. [GTypeAmple](Paper9/GTypeAmple.lean) identifies ampleness with zero-dimensionality of the compact Hausdorff unit space. [ReiterVariation](Paper9/ReiterVariation.lean) proves the exact factor of two between the one-sided estimate and the sum norm. [GTypeFinal](Paper9/GTypeFinal.lean) proves equality, order and common representation by stacks of units.
* Germ systems use charts in the ambient space, with equality on a neighborhood. [AFDefs](Paper9/AFDefs.lean) uses local separation of classes, closedness and moves inside the relation. In this description a tower refines an earlier system by including its relation. Local separation forces agreement of the germs. [AFLevels](Paper9/AFLevels.lean) constructs finite clopen tower presentations, including the partition and the exact class formula.
* [EmbedDefs](Paper9/EmbedDefs.lean) requires continuity, injectivity and both directions of the reduction to binary eventual equality. Lemma 27 uses a finite priority set followed by enumeration order. Its abstract termination assertion rules out infinite runs with distinct states. The stabilizer construction supplies distinctness.
* Two applications in §11 are consequences of the proofs in §§4 and 8. [AFUnionGerms](Paper9/AFUnionGerms.lean) takes maxima of the witnessing stages. [LampFree](Paper9/LampFree.lean) handles free minimal actions of the **binary** lamplighter group. The separate note on unrestricted minimal lamplighter actions is outside this project.
* [PrintedCases](Paper9/PrintedCases.lean) gives the standard Borel and compact Hausdorff zero-dimensional specializations, positive rounds in Lemma 2, the actual image equality in Lemma 4 and the ordinary finite-class conclusion of H. The more general versions in [CutTheorems](Paper9/CutTheorems.lean) and [WorldTails](Paper9/WorldTails.lean) remain available. Instructions are total on the ambient space. When there are no target rows and at least one source row, [`Printed.no_rows`](Paper9/PrintedCases.lean) starts with a map on its actual domain, proves emptiness and gives the reserve.
* [CutRemainder](Paper9/CutRemainder.lean) proves the order test via a bijective packing onto an admissible part of each target row, with admissible remainder. [GermRepresentatives](Paper9/GermRepresentatives.lean) converts the partial representatives in (G1)–(G2) to an atlas on a closed subrelation, recovers partial representatives from an atlas and gives the common system lemma with partial inputs. [AFFlipCylinders](Paper9/AFFlipCylinders.lean) establishes the fair-bit law on any finite coordinate set. [NearSequences](Paper9/NearSequences.lean) checks both versions of (C3).
* [PrintedExtensions](Paper9/PrintedExtensions.lean) states Lemmas 12, 18 and 19 with the inclusion of towers and the agreement of germs together, and Theorem 9 and Proposition 14 with the realization and its minimality together. For Lemma 12 it starts from the given exhaustion, as `Absorb.lemma12_full` does. Bare inclusion of two AF relations would not justify compatible germs. Lemma 19 follows from `Tower.lemma19_general`. `Edition.free_test` passes between null fixed sets for the separate elements and for their countable union in H. The shorter capture construction under (B) is used in Proposition 20.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper9
lake env lean --run ../../../tools/check_lean_imports.lean Paper9
lake env lean --run ../../../tools/check_lean.lean Paper9 Paper8
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
