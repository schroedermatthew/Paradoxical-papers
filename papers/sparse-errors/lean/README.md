# Lean proofs for *Hyperfinite subrelations with sparse errors in amenable actions*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Reading the proof

Start with `SparseErrors.theoremB` in [Named](SparseErrors/Named.lean). It uses `theoremsAB` with invariance under partial translations, discharged from the full Borel-bijection hypothesis. The intermediate reduction `theoremsAB_of_fixing` asks for a Borel assignment and finite rational failure rates satisfying (5). [Fixing](SparseErrors/Fixing.lean) supplies these data from the finite color experiments. The proof derives `Priority.Labeling`, which supplies the transfers for the priority tests. Then `lemma2_of_labeling` gives the single-set enlargement in [Rounds](SparseErrors/Rounds.lean). The earlier `theoremsAB_of_enlargement` handles all subsequent stages. The proof constructs the test exhaustion, iterates that step through the first \(n+1\) listed sets in round \(n\), and takes the increasing union. The resulting \(F\) precedes every choice of test, sample, point and probability. The set \(Z\) depends only on \(F\) and the action.

The following names are in the namespace `SparseErrors`.

| Manuscript | File and declaration | Scope |
| --- | --- | --- |
| §1, interval example | [Samples](SparseErrors/Samples.lean) · `jump`, `interval_sample` | Uniform strict discrepancy bound by telescoping the floor function. |
| §1, definitions and (1)–(2) | [Transfers](SparseErrors/Transfers.lean) · `IsTransfer`, `IsTransfer.expansion` | Nonnegative mass, support, row and column sums imply the finite expansion inequality. |
| §§1, 1.2, errors and restrictions | [Stages](SparseErrors/Stages.lean) · `errors_mono`, `IsTransfer.restrict`, `eventually_covers`, `expansion_of_stages` | Enlarging the relation and shrinking the test can only remove sources. |
| §1.2, Borel data | [Borel](SparseErrors/Borel.lean) · `BorelTransfer.restrict`, `Stages.exhausts`, `Stages.final_transfer`, `theoremA_of_stages` | From (4) to the full conclusion of A, including one finite rational range for each transfer. |
| §2, Borel coloring | [Rank](SparseErrors/Rank.lean) · `Priority.independent`, [Coloring](SparseErrors/Coloring.lean) · `Priority.coloring` | Countable independent sets and a greedy coloring with at most the size of a symmetric move set containing the identity. |
| §2, one color | [Minimize](SparseErrors/Minimize.lean) · `Accounting.minimize` | Given a Borel block partition and the averaging identity for the menu of new loads, there is a Borel minimizing choice constant on each block. |
| §2, finite experiments | [Refresh](SparseErrors/Refresh.lean) · `Experiment.refresh`, `Experiment.restrict`, [Trial](SparseErrors/Trial.lean) · `Experiment.average`, `Experiment.rate_good` | Swapping in a fresh independent label proves the averaging identity. Every rate is Borel with finite rational range. |
| §2, (5) | [Classes](SparseErrors/Classes.lean) · `Priority.classes`, [Lift](SparseErrors/Lift.lean) · `Experiment.at_sites`, [Successive](SparseErrors/Successive.lean) · `Experiment.one_color`, `Experiment.successive` | Blocks of centers with a common site, lifting a minimizer to sites and iteration through all colors. |
| §2, Lemma 1 | [Distinct](SparseErrors/Distinct.lean) · `Experiment.initial`, `Experiment.independent_sites`, [LemmaOne](SparseErrors/LemmaOne.lean) · `lemma1` | Any finite nonempty discrete alphabet. Independent labels are sampled on the distinct sites. Each recipient has its own initial probability as bound. |
| §2, (5) to transfers | [Values](SparseErrors/Values.lean) · `Accounting.Good.sites`, [Block](SparseErrors/Block.lean) · `Accounting.transition`, [Flow](SparseErrors/Flow.lean) · `Accounting.Flow.compose`, [Reverse](SparseErrors/Reverse.lean) · `Accounting.run`, `Accounting.Flow.transfer`, `Priority.Fixing.labeling` | Row sums, the zero-denominator case, incoming estimates, finite rational range and Borel measurability through the product of transitions. |
| §3, (6) and priority estimates | [Shape](SparseErrors/Shape.lean) · `Priority.shape`, [Keys](SparseErrors/Keys.lean) · `Priority.keys_card`, [Probability](SparseErrors/Probability.lean) · `Priority.failure_bound` | Construct the right shape and bound the failure count by symmetry and a union bound including possible ties. |
| §3, Borel selection | [Selection](SparseErrors/Selection.lean) · `Priority.representatives`, `Priority.chooseSite`, [Labels](SparseErrors/Labels.lean) · `Priority.measurable_win` | Search for class representatives and minimum priorities, keeping multiplicities. |
| §§2–3, the priority experiment | [Slots](SparseErrors/Slots.lean) · `Priority.independent_slots`, [Fixing](SparseErrors/Fixing.lean) · `Priority.fixing` | The §2 construction on vector labels, with the exact law on the active slots. [Trivial](SparseErrors/Trivial.lean) also treats actions fixing every point separately. |
| §3, Lemma 2 | [Merge](SparseErrors/Merge.lean) · `Priority.agreement`, `Priority.merge`, [Conditional](SparseErrors/Conditional.lean) · `lemma2_of_labeling`, [Fixing](SparseErrors/Fixing.lean) · `lemma2` | The bounds are fixed from a left Følner sequence before the action. |
| §3, iteration giving (4) | [Rounds](SparseErrors/Rounds.lean) · `BorelTransfer.widen`, `Enlargement.round`, `Enlargement.stages` | Equality at stage zero, successive enlargements, unions of the moves and restriction of earlier transfers. |
| §3.1, shift | [Shift](SparseErrors/Shift.lean) · `Tiles.coding`, `Tiles.pull_bound`, `Tiles.ET2` | Equivariant measurable embedding and pullback. The intermediate partition statement is proved below. |
| §3.1, enlargement | [Spread](SparseErrors/Spread.lean) · `uniform_transfer`, [Tiles](SparseErrors/Tiles.lean) · `Tiles.step`, [Alternative](SparseErrors/Alternative.lean) · `Tiles.stages` | Bounded multiplicity at each boundary point, spreading within each part, iteration and common finite sets for all actions. |
| §3.1, subgroup | [SubgroupSamples](SparseErrors/SubgroupSamples.lean) · `Tiles.subgroup_sequence` | Subgroup amenability by [Paper 9](../../amenable-actions/lean/Paper9/OrbitGSection.lean), then conversion to a left Følner sequence. |
| §3.1, good classes | [Reserve](SparseErrors/Reserve.lean) · `Tiles.measurable_spoiled`, `Tiles.reserve` | Borel bad classes and exactly the stated number of reserved vertices on each good class, including a possible empty reserve. |
| §3.1, counting | [ClassSample](SparseErrors/ClassSample.lean) · `Tiles.class_visits`, [Supply](SparseErrors/Supply.lean) · `Tiles.enough_size`, `Tiles.supply` | Repeated visits, the small-orbit exception and one finite set of moves with twice as many available destinations as sources. |
| §3.1, comparison | [WindowMatch](SparseErrors/WindowMatch.lean) · `Tiles.window_chart`, `Tiles.window_match` | The destination index and point determine the center. Comparison supplies a Borel injection with a finite move list. |
| §3.1, absorption | [Absorb](SparseErrors/Absorb.lean) · `Tiles.regroup`, `Tiles.absorb` | Keep each good class, add the assigned points and bound the new boundary strictly. |
| §3.1, partition existence | [TileExistence](SparseErrors/TileExistence.lean) · `Tiles.generated`, `Tiles.partition`, `Tiles.et2`, `Tiles.partition_stages` | Apply Lemma 2 once to equality in the generated subgroup. Supply the specialized shift result and then (4) for the whole space. |
| §3.1, diameter and consequences | [WholeSpace](SparseErrors/WholeSpace.lean) · `Tiles.bounded_words`, `Tiles.schreier_partition`, `Tiles.whole_space` | A uniform word bound in the given test, then the same relation for A and B(a) on the whole space. |
| §4.1, relative frequency | [Samples](SparseErrors/Samples.lean) · `relative` | The proportion among visits tends to zero when the fraction of visits stays bounded away from zero. |
| §4.1, Lemma 3 and (7)–(8) | [Transfers](SparseErrors/Transfers.lean) · `sum_first`, `first_inverse`, `IsTransfer.outgoing`, `IsTransfer.incoming`, `IsTransfer.count`, `lemma3` | Repeated group visits count separately, even with stabilizers. |
| §4.1, Theorem B(a) and (3) | [Density](SparseErrors/Density.lean) · `LeftFolner.enlarged`, `density_le`, `eventually_density_lt`, `theoremB_a` | All nonempty left Følner samples, given only the transfer estimates in (4) for the whole space. |
| §4.2, integration | [Measure](SparseErrors/Measure.lean) · `inside_bij`, `measurable_share`, `IsTransfer.share_integral`, `IsTransfer.measure_le`, `measure_zero_of_transfers` | The change of variables uses only partial translations inside the listed set. |
| §4.2, Theorem B(b) | [Agreement](SparseErrors/Agreement.lean) · `Stages.stage_measure`, `Stages.error_null`, `agreement_iff`, `theoremB_b` | From (4) to a common invariant measurable set with full ambient classes and hyperfinite restriction. |
| §4.2, finitely many hits | [Agreement](SparseErrors/Agreement.lean) · `Stages.finite_hits` | A finite nonempty intersection with a listed set forces the whole orbit into \(Z\). |
| §§1–4, reductions | [Main](SparseErrors/Main.lean) · `theoremsAB_of_enlargement`, [Conditional](SparseErrors/Conditional.lean) · `theoremsAB_of_labeling`, [Reverse](SparseErrors/Reverse.lean) · `theoremsAB_of_fixing` | Intermediate implications. The joint proof uses the reduction to (5) and discharges that hypothesis with the color construction. |
| §§1–4, (4), A and B together | [Theorems](SparseErrors/Theorems.lean) · `finite_stages`, `theoremsAB` | Displacement and transfer bounds are chosen before the space and action. One relation works for every listed set, finite test, integer bound, sample sequence and restriction probability. |
| §§1–4, printed statements | [Named](SparseErrors/Named.lean) · `theoremA`, `theoremB` | B includes A with the same witness and uses invariance for all partial Borel bijections in the restriction. |
| §4.2, invariance | [Invariant](SparseErrors/Invariant.lean) · `InvariantOn.partial` | Invariance under partial Borel bijections in the relation gives the partial translation law. |
| §4.2, finite additivity | [Charge](SparseErrors/Charge.lean), [Additive](SparseErrors/Additive.lean) · `Charge.estimate`, `Charge.vanish` | Integration of finite-range functions and nullity for one finite test. |
| §§4.2 and 5.2, vertical translations | [Slice](SparseErrors/Slice.lean) · `Vertical.copy`, `Vertical.slice`, `Vertical.slice_density`, `Vertical.no_probability`, [Supplement](SparseErrors/Supplement.lean) · `Vertical.singleton` | Slice relation, disjoint vertical shifts, uniform density zero and nonexistence of an ambient invariant probability. |
| §4.3, integral units | [Units](SparseErrors/Units.lean) · `Units.enough`, `Units.room`, [Route](SparseErrors/Route.lean), [Packing](SparseErrors/Packing.lean) · `Units.chart` | Rounding, distinct source and target slots and a finite measurable placement of one more copy than available target sheets. |
| §4.3, Corollary 4 | [Packing](SparseErrors/Packing.lean) · `comparison_amenable`, `corollary4`, `simultaneous_packing` | Application of `Paper9.theoremA` to k copies of the error set. |
| §5.1, Example 5 | [Axis](SparseErrors/Axis.lean) · `Axis.limit`, `Axis.visits` | Dyadic limit by signs and the exact relative error count. |
| §5.1, dyadic squares | [Squares](SparseErrors/Squares.lean) · `Axis.dyadic`, `Axis.rim_card`, [Dyadic](SparseErrors/Dyadic.lean) · `Axis.level`, `Axis.example5` | Four boundary strips, incoming counts including the extra axis row, and both transfers. |
| §5.1, samples and charges | [Boxes](SparseErrors/Boxes.lean) · `Axis.box_folner`, `Axis.no_agreement`, [Ultralimit](SparseErrors/Ultralimit.lean) · `Charge.invariant`, `Axis.null_errors`, `Axis.example_charge` | No point has full agreement. A Følner ultralimit gives an invariant charge with all finite errors null and their union of mass one. |
| §5.2, Proposition 6 | [Pull](SparseErrors/Pull.lean) · `OnSet.pull`, [Glue](SparseErrors/Glue.lean) · `Hyperfinite.glue`, [Cover](SparseErrors/Cover.lean) · `OnSet.cover`, [Six](SparseErrors/Six.lean) · `proposition6` | Countable saturation argument, nonhyperfinite restriction from one missed move, transfers and uniform density zero. |
| §5.2, final observation | [AllSets](SparseErrors/AllSets.lean) · `all_subsets` | Singleton tests with factor two force equality with the orbit relation. |

The primary proof uses neither comparison nor the partition result. The conditional deduction in [Alternative](SparseErrors/Alternative.lean) is the paper’s application of the partition conclusion attributed to Elek and Timár. The paper also proves exactly the case needed for these Schreier graphs, as does [TileExistence](SparseErrors/TileExistence.lean). This direct proof of the partition input reuses Lemma 2 and comparison. Neither the general graph theorem nor the historical and literature comparisons are claims proved here.

## Bookkeeping and assumptions

- The downstream arguments use measurable translations and a measurable diagonal. On a standard Borel space these express the regularity used in those steps. The proof never takes freeness or countability of the space of points as a hypothesis.
- The bounds for one step are a fixed pair of functions of \(D,T,h\). For a supplied pair \(q\), the outputs \(D_n,L_n\) are computed from \(q\) and the exhaustion alone. The proof of `lemma2` chooses the pair once from a left Følner sequence for all the actions. The displacement sets in its proof are symmetric and contain the identity.
- The transfer sums use images of finite sets, so a source or recipient enters each sum once. The first move is the earliest in a fixed enumeration of \(L\). The common counting calculation uses the identity map for (1) and the orbit map for (7).
- For (3) the proof uses the eventual inequality for every threshold above \(1/n\), the epsilon form of the printed upper-limit estimate. Samples are nonempty, and the bound is uniform in the starting point.
- A probability on \(A\) is represented by its image under inclusion into \(X\), with mass one on \(A\). `PartialInvariant` requires preservation between the two restrictions to the domain and image of each partial group translation. These bijections are among the ones in the paper's invariance assumption. The printed theorem invokes `InvariantOn.partial` to derive precisely these translation laws. The proof uses no ambient invariance. The finite sums of nonnegative real entries are integrated using extended nonnegative reals.
- `agreement_iff` identifies the all-moves test with equality to the entire orbit. The proof of hyperfiniteness uses the subspace of such points and restricts the original stage relations to it.
- In §3.1, the diameter bound is expressed by a power of the test with the identity adjoined. This allows shorter words to be padded with identity letters. The injection from the doubled source index list can be restricted to one more copy than the destination count as soon as it is chosen. The printed proof makes that restriction immediately before applying comparison.
- Corollary 4 uses the first-move mass multiplied by twice the scale parameter and rounded down. The loss from rounding is at most the length of the move list. Choosing the parameter one larger than that length leaves enough units at each copied source and never exceeds the target capacity. The placement uses the finite sheet permutations of the comparison theorem.
- The square samples start at side one and use side j+1 at index j. The vertical slice is the last coordinate of the product. The translations in the special case of §4.2 use a trivial horizontal group.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build SparseErrors
lake env lean --run ../../../tools/check_lean_imports.lean SparseErrors
lake env lean --run ../../../tools/check_lean.lean SparseErrors Paper9 Paper8
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
