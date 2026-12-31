# Lean proofs for *Lamp rank and mean height for integrable cocycles*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

* [Almost.lean](LampSpeed/Almost.lean) states `LampSpeed.theoremA_ae` for a measurable cocycle, with the identity almost everywhere for each pair. [Lower.lean](LampSpeed/Lower.lean) proves `theoremA` on a common domain. It assumes integrability just on the indicated generators. With positive source rank it proves both the formula for **every** group element and the speed bound, including the contradiction at target rank zero.
* [Sharp.lean](LampSpeed/Sharp.lean) constructs the essentially free standard probability space and the cocycle in `theoremB`. [Attained.lean](LampSpeed/Attained.lean) applies A to that very witness for all positive ranks. The lower bound holds with equality, even at fractional speed.
* [Example.lean](LampSpeed/Example.lean) proves `Binary.nonintegrable` for every positive rank. This provides a pointwise free ergodic action, exact heights, trivial kernel and a generator with infinite integral of word length.

## Proof map

All names below are relative to `LampSpeed` unless a different library is named. Each row identifies the argument a reader should compare with the manuscript.

| Place | Claim and Lean declarations | Sources |
| --- | --- | --- |
| §1 | Laurent semidirect product, factorization and generation by the shift and a finite generating family. `Wreath.factor`, `Wreath.generate`, `Wreath.shortest`, `Wreath.height_le` | [Source](LampSpeed/Source.lean), [Words](LampSpeed/Words.lean) |
| §1 | Dimension over the fraction field, free plus one cyclic quotient and the free case. `Strip.rank_fraction`, `Strip.rank_free_cyclic`, `rank_power` | [StripRank](LampSpeed/StripRank.lean), [StripExamples](LampSpeed/StripExamples.lean), [Attained](LampSpeed/Attained.lean) |
| §1, (1) | `Transport` records measure preservation, the invariant-set criterion, the measurable cocycle and label, and almost sure finiteness counting group elements. `rectify` makes the law simultaneous. `orbit_map` and `orbit_kernel` prove the orbit-map remark. | [Transport](LampSpeed/Transport.lean), [Almost](LampSpeed/Almost.lean), [Orbit](LampSpeed/Orbit.lean) |
| §1 | The two examples removing hypotheses use the literal quotient by the shift minus one and two equally weighted fixed points. `RankZero.asInt`, `RankZero.counterexample`, `Opposite.nonergodic_example` | [RankZero](LampSpeed/RankZero.lean), [Opposite](LampSpeed/Opposite.lean) |
| §1, Commensurable groups | The elements with height divisible by b form a subgroup of index b, and this subgroup is the group of rank kb. Its shift has height b in the first group and k in the second. `Phase.divisible`, `Phase.index_divisible`, `Phase.blocks`, `Phase.commensurable` | [Commensurable](LampSpeed/Commensurable.lean), [SharpGroup](LampSpeed/SharpGroup.lean) |
| §2, Lemma 1 | Signed coefficients on consecutive sites, normalization, division toward zero, and polynomial cost of the low sites. The printed statement is `Strip.lemma1_quotient`. `Strip.normalized_count`, `Strip.lemma1` | [StripArrays](LampSpeed/StripArrays.lean), [StripTorsion](LampSpeed/StripTorsion.lean), [StripExamples](LampSpeed/StripExamples.lean) |
| §2, Lemma 2 | One nonzero multiplier and a quotient detect the input. The printed statement, for words in a strip, is `Wreath.lemma2_words`. `Strip.denominators`, `Strip.detect_injective`, `Strip.free_cost`, `Strip.signed_arrays`, `Strip.lemma2` | [StripDefs](LampSpeed/StripDefs.lean), [StripRank](LampSpeed/StripRank.lean), [StripCost](LampSpeed/StripCost.lean), [StripArrays](LampSpeed/StripArrays.lean), [Strip](LampSpeed/Strip.lean), [StripWords](LampSpeed/StripWords.lean) |
| §3 | Propagation of integrability, additivity of mean height, step cost and drift. `moment_of_generators`, `Transport.mean_mul`, `Transport.total_cost`, `Transport.average_height`, `obs_integral` | [Transport](LampSpeed/Transport.lean), [Moment](LampSpeed/Moment.lean), [StepMean](LampSpeed/StepMean.lean) |
| §3 | Inverse lamp coefficients, recovery of the vector list and joint ergodicity. `Wreath.path_lamp`, `Wreath.recover`, `Transport.joint`, `Transport.sum_height`, `Transport.step_length` | [Endpoints](LampSpeed/Endpoints.lean), [StepLaw](LampSpeed/StepLaw.lean) |
| §3, Lemma 3 | Product law, skew shift, harmonic conditional probability, finite prefixes and the zero-one conclusion. `Walk.first_steps`, `Walk.skew_preserving`, `Walk.chance_constant`, `Walk.skew_ergodic` | [WalkDefs](LampSpeed/WalkDefs.lean), [WalkShift](LampSpeed/WalkShift.lean), [WalkHarmonic](LampSpeed/WalkHarmonic.lean), [WalkErgodic](LampSpeed/WalkErgodic.lean) |
| §3, (3) | Finite maximal inequality for negative drift, path estimate, subtraction of adjacent sums and convergence in probability. The printed statement, for the heights and step lengths of the cocycle, is `Transport.lemma3`. `Walk.bounded_of_integral_neg`, `Walk.max_path_ae`, `Walk.max_step_ae`, `Walk.lemma3` | [WalkMaximal](LampSpeed/WalkMaximal.lean), [Walk](LampSpeed/Walk.lean), [StepPath](LampSpeed/StepPath.lean) |
| §4 | Label truncation, finite list of moves, Markov bound, preservation by digit translations and the strict majority. `Transport.large_test`, `Transport.count`, `Walk.good`, `select_many`, `Transport.many_paths`, `Transport.trials` | [Multiplicity](LampSpeed/Multiplicity.lean), [WalkGood](LampSpeed/WalkGood.lean), [Selection](LampSpeed/Selection.lean), [Trials](LampSpeed/Trials.lean) |
| §4, (2)–(4) | The shortest words of the inverse factors joined to one word in the strip, strip width, logarithmic estimate and the three limits. `Wreath.InStrip.append`, `path_word`, `path_capacity`, `first_limit`, `speed_at_width`, `speed_limit`, `drift_bound` | [StripWords](LampSpeed/StripWords.lean), [StripPath](LampSpeed/StripPath.lean), [Rates](LampSpeed/Rates.lean), [Lower](LampSpeed/Lower.lean) |
| §4, Theorem A | One corrective integer write and repeated zero entries force the mean to vanish on lamps. `Transport.remove_bias`, `theoremA`, `zero_target_impossible`, `theoremA_ae`, `all_drifts` | [Bias](LampSpeed/Bias.lean), [Lower](LampSpeed/Lower.lean), [Almost](LampSpeed/Almost.lean), [Attained](LampSpeed/Attained.lean) |
| §5, Theorem B | Flattening, phase rotation, carry and multiplication. `Phase.flatten_shift`, `Phase.wreathEquiv`, `Phase.carry_mul`, `Phase.code_mul` | [PhaseGroup](LampSpeed/PhaseGroup.lean), [SharpGroup](LampSpeed/SharpGroup.lean), [PhaseCode](LampSpeed/PhaseCode.lean) |
| §5 | Bernoulli zero-one calculation, fixed-point nullity, transitivity and product action. `Phase.zero_one`, `Phase.fixed_null`, `Phase.essentially_free`, `Phase.ergodic` | [PhaseBernoulli](LampSpeed/PhaseBernoulli.lean), [PhaseAction](LampSpeed/PhaseAction.lean) |
| §5 | Bounded costs, mean and phase label. `Phase.mean_height`, `Phase.label_kernel`, `Phase.constant_label_kernel`, `Phase.theoremB`, `theoremB`, `attained` | [PhaseCode](LampSpeed/PhaseCode.lean), [Phase](LampSpeed/Phase.lean), [Sharp](LampSpeed/Sharp.lean), [Attained](LampSpeed/Attained.lean) |
| §5 | Identity output at rank increase, the two-to-one example and truncation for a measurable change of origin. `Phase.small_shift`, `Phase.rank_two_one`, `Phase.mean_after_change`, `Phase.no_unit_change` | [Attained](LampSpeed/Attained.lean), [PhaseCode](LampSpeed/PhaseCode.lean), [PhaseTruncation](LampSpeed/PhaseTruncation.lean), [BinaryInfinite](LampSpeed/BinaryInfinite.lean) |
| §5 | Measurable minima, position of each old class, recursion, recovery from the order of the marks and eventual translation. `Binary.Exhaustion.position`, `Binary.Exhaustion.blocks`, `Binary.Blocks.recover`, `Binary.Exhaustion.tail`, `Binary.Blocks.finite_diff` | [BinaryClasses](LampSpeed/BinaryClasses.lean), [BinaryGaps](LampSpeed/BinaryGaps.lean), [BinaryBlocks](LampSpeed/BinaryBlocks.lean) |
| §5 | Binary target, quotient by two, exact height, pointwise kernel and infinite first moment. `Binary.quotientEquiv`, `Binary.encoding`, `Binary.infinite_mean` | [BinaryCocycle](LampSpeed/BinaryCocycle.lean), [Binary](LampSpeed/Binary.lean), [BinaryInfinite](LampSpeed/BinaryInfinite.lean) |
| §5 | Additive boxes, right Følner rectangles, averaging and summable errors. `Folner.additive`, `rightFolner`, `InvariantSampling.Choices.finite_partitions_real`, `ae_partitions` | [FolnerAdd](LampSpeed/FolnerAdd.lean), [Folner](LampSpeed/Folner.lean), [ChoicesFinite](../../invariant-sampling/lean/InvariantSampling/ChoicesFinite.lean), [Partitions](LampSpeed/Partitions.lean) |
| §5 | Restriction to a conull domain and the common tails give the free action and its exhaustion. `restrict_free`, `Binary.exhausted_action`, `Binary.nonintegrable` | [Restrict](LampSpeed/Restrict.lean), [Example](LampSpeed/Example.lean) |

## Same arguments, other bookkeeping

* Both coefficient rings use `LaurentPolynomial ℤ`. The two independent module structures determine the two shifts. Rank uses Mathlib’s finite rank over the ring, with a proof of equality to dimension after extension to its fraction field. The two spanning lists in A supply finite generation. The proof derives countability of the source.
* The lower bound works on arbitrary measurable probability spaces with the stated action. The existence examples supply standard Borel spaces. The label kernel counts moves even at points with stabilizers. Finiteness is assumed only almost everywhere. No reverse cocycle or uniform fiber bound is assumed.
* Finite sets of outputs are covered by explicitly bounded finite supersets. The interval starts at an arbitrary integer. In `first_limit` the budget coefficient includes the factor eight.
* Lemma 1 is applied to a generator of N/U, which is killed by Q. `Strip.lemma1` says this for every module element killed by Q, and the printed statement is the case S/(Q). Lemma 2 is first proved for lamp arrays, `Strip.lemma2`, and then for words.
* The uniform list of writes uses finite indices so repetitions keep their multiplicities. Signed digits are coded by adding the radius. The strict majority is selected by translations of whole lists. The skew-product lemma allows arbitrary positive probabilities on a finite step alphabet. The proof only needs uniform lists for the bias argument. The conclusion for arbitrary finite laws is `all_drifts`.
* `Phase.Lamp` is the flattened model. The isomorphism preserves the shift and height. The freeness of R over ℤ[uⁿ,u⁻ⁿ] appears as the same row of integer lamps read in longer blocks. In the binary example the paper’s block n+1 has the endpoints `A n` and `B (n+1)` in Lean.

## What is not covered

* The general Connes–Feldman–Weiss theorem, what the paper says about other work, the research history and priority are outside the proof.
* The kernel cannot verify the correspondence between prose and declarations.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build LampSpeed
lake env lean --run ../../../tools/check_lean_imports.lean LampSpeed
lake env lean --run ../../../tools/check_lean.lean LampSpeed InvariantSampling OccasionalBounds Paper1
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
