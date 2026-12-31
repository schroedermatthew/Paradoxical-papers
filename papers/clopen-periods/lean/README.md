# Lean proofs for *Periods of Clopen Equidecomposition*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Guide to the claims

| Claim | What to check | Declaration and source |
| --- | --- | --- |
| §§1–2, copies | Piece labels and multiplicity equations in both directions | [Tagged.forget, Moves.tagged, equidecomp_iff](Paper5/Tagged.lean) |
| Printed assumptions | All four parts of A, unconditional divisibility, the rank in Lemma 1, the window in Lemma 12 and the simultaneous extension in Proposition 13 | [Printed.theoremA, theoremA_b, lemma1, lemma12, proposition13, proposition13_onto](Paper5/PrintedResults.lean) |
| A(a) | Infinite period and signed clopen charges, including rational charges | [theoremA_a](Paper5/Charges.lean) |
| A(b), threshold | Necessary divisibility, least threshold, both directions above it, equality at infinite period | [theoremA_b, infinite_iff_equal](Paper5/Threshold.lean), [first_doubling](Paper5/Corollaries.lean) |
| §2.1, invariant algebras | Membership vectors, clopens, simple functions, charges, pieces and period | [SetSystem.cell_trace](Paper5/AlgebraSpace.lean), [simple_iff, period_iff, charge_iff, pieces_iff, classification](Paper5/AlgebraCounts.lean) |
| A(c) | Classification from two disjoint copies and the open and closed pieces | [theoremA_c](Paper5/OpenPiece.lean) |
| A(d), (1) | Positive differences, uniform rounding, comparison and the first doubling | [positive_of_no_probability](Paper5/ChargeSeparation.lean), [threshold](Paper5/AmenableWeights.lean), [theoremA_d, TopologicallyAmenable.equidecomp_iff](Paper5/AmenableComparison.lean) |
| §§1.3, 2.3 | Amenability and invariant probabilities, including the exact nonamenable obstruction | [invariant_probability_of_amenable, TopologicallyAmenable.amenable_of_probability](Paper5/AmenableCases.lean), [cantor_of_free_minimal](Paper5/BoundaryPeriodOne.lean) |
| §1.4 | Order of the class of one under the stated map, given the order of the unit | [order_of_unit_image](Paper5/Audit.lean) |
| §3.1 | Arbitrarily large positive values and two-part variation | [ClopenCharge.unbounded, unbounded_variation](Paper5/ChargeVariation.lean) |
| Lemma 1, (6) | Integral charge on finite and infinite words, residue charge on the boundary and the first-letter identity | [lemma1a, lemma1b, Boundary.equation6](Paper5/Boundary.lean) |
| §3.2, opening example | Period at rank r. One copy makes four and seven, three double, one cannot double | [Boundary.period_ends, Boundary.rank_four](Paper5/BoundaryExample.lean) |
| Proposition 2, Figure 1 | All thresholds and periods on one underlying Cantor space, with a fixed countable free group | [ThresholdCone](Paper5/ThresholdCone.lean), [Ambient.countable_ambient](../../matching-spectra/lean/Paper2/ConeSchedule.lean), [Swaps](Paper5/Swaps.lean), [Model.proposition2](Paper5/Realization.lean), [figure_one](Paper5/Examples.lean) |
| §3.3, after Proposition 2 | For threshold at least two there are no two disjoint clopen copies, no invariant probability and no topological amenability | [threshold_obstructions](Paper5/Audit.lean) |
| Proposition 2, second proof | Free boundary at q = 1, one-generator monoid, clopen representative, countable group of piecewise translations and all copy counts | [Boundary.proposition2_one](Paper5/AEBoundary.lean), [AEMonoid.presented](Paper5/AEMonoid.lean), [AE.clopen_generator](Paper5/AEAmbient.lean), [AE.transfer](Paper5/AETransfer.lean), [AE.proposition2](Paper5/AraExel.lean) |
| Lemma 3, (7) | Products, coinduction and removal of a charged factor | [lemma3a_printed, Charge.product](Paper5/ChargeProduct.lean), [lemma3b_printed, Coind.charge](Paper5/CoindCharge.lean), [Charge.remove_factor](Paper5/ChargeSlices.lean) |
| §4.1, common refinement | Single-box calculation, row and column sums, well-defined value, additivity and invariance | [partition_exists, Partitions.common](Paper5/ChargeBoxes.lean), [Box.refine, Partitions.independent, grid_sum, grid_add, invariant](Paper5/ChargeRefinement.lean) |
| After (7) | Binary products and change of coefficients | [Charge.pair_product](Paper5/ChargeSlices.lean), [Charge.withIntegerFactor_product](Paper5/ChargeAuxiliary.lean) |
| Lemma 4, Proposition 5 | Fixed-point-free factors and the finite-order obstruction over a commutative ring | [lemma4, rational_free_charge](Paper5/ChargeFree.lean), [proposition5](Paper5/ChargeTorsion.lean) |
| Proposition 6, §4.3 | Integer valuation, absence of probability and exact refinement. Extra free factor with a prescribed charge | [ChargeEuler](Paper5/ChargeEuler.lean), [ChargeCoding](Paper5/ChargeCoding.lean), [proposition6](Paper5/ChargeProbability.lean), [proposition6_exact](Paper5/ChargeExact.lean), [free_no_probability](Paper5/ChargeAuxiliary.lean) |
| §§5.1–5.2, (8) | Finite edge orbits, correct balance, unique orientation, injective rays and common tails | [Hypotheses.family](Paper5/GroveFamily.lean), [balance](Paper5/GroveBalance.lean), [Balanced.realize, Balanced.ends](Paper5/GroveEnds.lean) |
| (9), (10) | Layer sums, mixing torsion factor and its infinite period | [equation9](Paper5/GroveLayers.lean), [TorsionFactor.charge, torsion_factor](Paper5/Mixing.lean) |
| Lemma 7, (11)–(19) | Descent for arbitrary base functions and the weighted converse | [Printed.lemma7, lemma7](Paper5/ForestRelations.lean), [Grove.Family.lemma7_converse](Paper5/GroveConverse.lean) |
| Proposition 8, §7.5 | Divisibility, coprime layer counts and the one-layer version | [Printed.proposition8, proposition8](Paper5/ForestRelations.lean), [layers_period, single_period](Paper5/GroveChoiceLayers.lean) |
| §7.5 example | The full product has period two. A closed equivariant embedding of the constant strings has period one | [FullProduct.shift, full, restricted, example75](Paper5/FullProduct.lean) |
| Proposition 9, Figure 3 | Stack injections, signed cycle weights, the two blocks and exact base | [large](Paper5/TwoForestsPacking.lean), [valuation](Paper5/TwoForestsCycles.lean), [Arrows.cycle_pattern](Paper5/CyclePattern.lean), [Arrows.proposition9](Paper5/TwoForestsProp.lean) |
| Lemma 10 | Borel absorption and mutual absorption | [lemma10, absorb_factor, absorb_mutually](Paper5/Absorb.lean) |
| B | Simultaneous Borel models including the exact case, with all periods | [theoremB](Paper5/AllPeriods.lean), [Arrows.Models, build_supported](Paper5/TwoForestsModels.lean), [storeBits, omega_period](Paper5/MovingGrove.lean) |
| Lemma 11 | Basis, cyclic kernel and equivariant boundary homeomorphism | [BoundarySubgroup](Paper5/BoundarySubgroup.lean), [lemma11](Paper5/BoundaryScale.lean) |
| C(a–c) | Boundary identification, exact periods, Borel maps and all 2m nonempty pieces | [identify](Paper5/FixedGroveHome.lean), [Fixed.theoremC](Paper5/FixedConclusion.lean), [two_per_copy](Paper5/BoundaryPieces.lean), [Simultaneous](Paper5/ExactModels.lean), [theoremC](Paper5/MainResults.lean) |
| B and C(c), §9 | Pairwise equivariant measurable equivalence through the common model | [Printed.pairwise_borel](Paper5/PrintedResults.lean) |
| Lemma 12 | Colorings, separated sets, the universal free coloring space and its period | [lemma12a, lemma12b, Coloring.exists_equivariant, separated_sets](Paper5/Color.lean), [ColorSpace.universal](Paper5/ColorSpace.lean) |
| Proposition 13 | Free minimal extensions, exact option, projection and all finite ring charges on the same extension | [proposition13, Insert.minimal_extension](Paper5/Extension.lean), [proposition13_exact, Insert.minimal_extension_exact](Paper5/ExtensionExact.lean) |
| (27), Lemma 14 | Positive parts including involutions, the good-set, buffer and layer estimates | [FlowSpace.divergence_mem](Paper5/ColorFlow.lean), [lemma14a, good_superset](Paper5/ColorGood.lean), [lemma14b, enlarge_good](Paper5/ColorBuffer.lean), [Cayley.lemma14c](Paper5/ColorLayers.lean) |
| §12, Figure 4 | Nested stages, enlargement, returns, recurrence and divisibility on the intersection | [ShapeExtend](Paper5/ShapeExtend.lean), [retained_advances](Paper5/StageAdvance.lean), [minimal_chain](Paper5/Recurrent.lean), [retained_limit](Paper5/ReductionStages.lean) |
| §13, Figure 5 | First eligible edges, placement, lower bound from the exterior forest and the common step | [ExteriorSelection](Paper5/ExteriorSelection.lean), [placement](Paper5/ExteriorPlace.lean), [ExteriorOrient](Paper5/ExteriorOrient.lean), [SharedRay](Paper5/SharedRay.lean), [ExteriorLower](Paper5/ExteriorLower.lean) |
| §13.1 | At most twice the cardinality minus two directed internal edges for a nonempty finite set | [Basis.count_edges, induced_edges, expansion](Paper5/ExteriorZero.lean) |
| §14.1 | One finite step set before every positive period. The space, bound and map can depend on the period | [uniform_pair](Paper5/UniformPacking.lean), [upper_subgroup](Paper5/UniformUpper.lean), [initial_fixed](Paper5/UniformFlow.lean), [Reduction.common_graph](Paper5/UniformGraph.lean) |
| (36) | Both strict bounds for every nonempty finite exterior set and the two closed cuts | [Cayley.boundary_estimate, closed_cuts_of_estimate](Paper5/BoundaryEstimate.lean) |
| (34)–(35), Lemma 16 | A common neighbor for each hole, distances at most m + 1, finite repair and directed connectivity | [Short.extend](Paper5/ReductionRoutes.lean), [Holes.retract, Short.crosses](Paper5/ReductionShort.lean), [Cayley.lemma16](Paper5/ColorRepair.lean) |
| §§14.3–14.4 | Continuous repair, uniform short paths, simultaneous insertions and the maps on retained stages | [continuous_repair, uniform_steps](Paper5/ColorLocalRepair.lean), [step](Paper5/ShapeFinish.lean), [repair_stages](Paper5/StageRepair.lean) |
| §14.3, marks | Continuous equivariant decoding and joint admissibility before projection | [Family.decode_marks, to_marked_stage, to_stage](Paper5/ShapeField.lean), [Placed.admissible](Paper5/ShapePlacement.lean) |
| §15.1 | One end for every finitely generated nonamenable subgroup in the absence of a free pair, and the subgroup alternative | [free_of_cut, NoFree.oneEnd_subgroup, dichotomy](Paper5/ReductionDichotomy.lean), [ambient](Paper5/ReductionAmbient.lean) |
| §1.3, §§13–15, alphabets | Two bits for period one and k + 3 for larger finite periods with a free pair. The paradoxical partition and general finite flow records in the other case | [FixedGrove.binary_one](Paper5/BinaryOne.lean), [Exterior.binary_subshift](Paper5/ExteriorGroveBinary.lean), [PeriodOne.minimal_subshift](Paper5/BoundaryPeriodOne.lean), [flow_subshift](Paper5/ExteriorGroveLimit.lean) |
| Proposition 15, D | Minimal finite-alphabet shift with a free Cantor factor, then free minimal models including infinite period and the exact option | [proposition15, theoremD](Paper5/MinimalPeriods.lean), [Subshift, BasePair.model, infinite_model](Paper5/ReductionModels.lean) |
| §15.2 | The involution example, all finite moduli and equality for exact nonamenable groups | [period_two, no_charge](Paper5/TorsionExample.lean), [borel_copyCounts, minimal_copyCounts](Paper5/CopyCounts.lean) |

## The shared forest proof

In [GroveDefect](Paper5/GroveDefect.lean) the defect of the lifted equation can only be seen near finitely many possible stops. [GroveRegular](Paper5/GroveRegular.lean) extracts a continuous coefficient from the orbit sum with a single stop. [GroveMass](Paper5/GroveMass.lean) proves the sum of the corrected defect is zero for every finite set of stops.

[GroveClear](Paper5/GroveClear.lean) clears a finite region without disturbing protected stops. [GroveKey](Paper5/GroveKey.lean) distinguishes ties from the stabilizer of a finite tuple. [GroveEliminate](Paper5/GroveEliminate.lean) eliminates the remaining defect by induction on the visible stops. [GroveWeighted](Paper5/GroveWeighted.lean) sums the weighted currents. [GroveProjection](Paper5/GroveProjection.lean) removes higher-degree monomials by testing independent edges and reducing pairs in a single tree.

B pulls back along the map storing incoming bits. C identifies the end space of the fixed coset forest. D uses the one-layer exterior forest. A common step increases the exponent sum, contradicting maximality on a finite discrepancy set. In each application the weight comes from Lemma 7. Open the scoped instances with `open Paper5.Grove` when working with these spaces.

## Bookkeeping and scope

- Mathlib gives the extension of a homomorphism to the divisible group of rationals used in §2.1. The paper includes the countable case. In §4.3 Mathlib gives total boundedness of the convex hull. The text expands the finite-net argument in each coordinate.
- The comparison in §2.3 permits any eligible port. The coloring arguments in §10 take the least available color. In §10 a field is required to take values in the specified hull when it is admissible. For a finite list its convex hull is closed. Without probability coordinates the margin parameter has no effect.
- In (20) a list without repetitions enumerates the cycle. Minimal failure of the zero-cylinder test says precisely that the set contains a critical cycle and no proper subset does. The signed sum in §8.4 can use the tail sign or the equal sign stored at the head.
- [BoundaryEstimate](Paper5/BoundaryEstimate.lean) proves (36) for all finite exterior sets with at least one vertex. [ColorRoute](Paper5/ColorRoute.lean) applies both conclusions of `closed_cuts_of_estimate` at zero unused capacity in Lemma 16.
- Stacks use complements and occurrence labels. Unused slots can be empty. The 2m pieces in C(b) are proved nonempty.
- Boundary weights are computed by recursion on the first letter. Summation at a fixed depth gives the same cylinder values. A positive index k is written n + 1 in Lemma 11.
- Intersections refine the partitions used to construct the product charge. Successive integration provides a second calculation of its value. A finite regular action in (10) uses the same underlying action transported to a finite index type.
- Ends use neighbor arrows. Their relation to the bit equations and rays is explicit in [GroveEnds](Paper5/GroveEnds.lean). Words, layers and scales use finite types and indices starting at zero.
- Lemma 14(c) sums over the permitted integral radii to select one. Condition (33) is equivalent to both deletion tests. In the vertex test the removed points remain as isolated singletons and cannot be in an infinite component. Uniform repairs use a finite clopen cover and a fixed order on the choices.
- The flow alphabet can be renamed by Boolean equality tests for each value. The map is injective. The binary statements give the smaller alphabets directly.
- General literature statements and comparisons, historical assertions, figure artwork and the subsequent constructions of Paper 6 are outside the claim. The specific case of the Ara–Exel input used in Proposition 2 is proved locally. For Paper 6 the checked input is the single graph and its initial flows. Lean does not verify that a sentence in Markdown has been translated correctly.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper5
lake env lean --run ../../../tools/check_lean_imports.lean Paper5
lake env lean --run ../../../tools/check_lean.lean Paper5 Paper4 Paper2 Paper1 BorelDet
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
