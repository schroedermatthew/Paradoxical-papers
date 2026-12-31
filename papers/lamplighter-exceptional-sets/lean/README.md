# Lean proofs for *Exceptional sets of hyperfinite exhaustions on the p-adic integers*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

The [root](ExceptionalSets.lean) imports every file below. Declaration names are relative to `ExceptionalSets`.

| Paper | File | Declarations and scope |
| --- | --- | --- |
| §1, waiting time | [Waiting](ExceptionalSets/Waiting.lean) | `Exhaustion.exists_bound`, `measurable_wait`, `wait_le`, `extended_iff`, `exceptional_iff` compare the stage test with the definition on residue balls. |
| §2, category | [Category](ExceptionalSets/Category.lean) | `category`, `uniform`, `avoid_all` give the local bounds and simultaneous avoidance of meager sets. |
| §2, words | [Paths](ExceptionalSets/Paths.lean) | `ball_closed`, `ball_open`, `Path.trace`, `Path.returns`, `Blocks`. The trace contains both endpoints. |
| Lemma 2 | [Blocking](ExceptionalSets/Blocking.lean) | `Stages.follows`, `Stages.blocks`, `Stages.lemma2` apply the finite-class contradiction to a returning translation. |
| §2, minimality | [Minimal](ExceptionalSets/Minimal.lean) | `blocks_inter`, `enumerate_balls`, `minimal_blocker` give minimality among closed blockers. |
| §§1–2, the specific action | [Affine](ExceptionalSets/Affine.lean) | `generators_apply`, `shift_returns`, `compact_core` give the prescribed maps and nonemptiness. |
| §3, path calculus | [Words](ExceptionalSets/Words.lean) | `Path.join`, `Path.rev`, `Realizes.sub` combine translations. |
| §3, binary words | [Collision](ExceptionalSets/Collision.lean) | `scale`, `word`, `collision` construct short words and a returning translation. |
| §3, finite count | [Counting](ExceptionalSets/Counting.lean) | `prefix_count`, `lemma4_bound` count starting residues at each precision. |
| Theorem 1 in part and Lemma 2 | [Main](ExceptionalSets/Main.lean) | `lemma2`, `theorem1_core`, `lemma4_of_independent` assemble the preceding results. |
| §3, algebraic case | [Integral](ExceptionalSets/Integral.lean) | `signed_monic`, `collision_integral` convert a binary collision at power one into integrality. |
| Lemma 4 | [Power](ExceptionalSets/Power.lean) | `bits_gap`, `independent_power`, `lemma4` use Kronecker’s theorem to remove the binary separation hypothesis. |
| §2, coordinates | [Chart](ExceptionalSets/Chart.lean) | `chart_onto`, `chart_ball`, `lift_ball` compare the two precisions. |
| §2, return paths | [Repeat](ExceptionalSets/Repeat.lean), [Returns](ExceptionalSets/Returns.lean) | `Path.translations`, `Path.dilation`, `correction`, `return_words` choose two words preserving the same ball. |
| Lemma 3 | [Expand](ExceptionalSets/Expand.lean), [Transfer](ExceptionalSets/Transfer.lean) | `Path.extend_translation`, `Returns.expand`, `Returns.block`, `lemma3_full`, `lemma3`, `pull_count` give the affine prefix maps, transfer blocking and count residues. |
| Theorem 1, (1) | [Box](ExceptionalSets/Box.lean), [Weaker](ExceptionalSets/Weaker.lean) | `local_count`, `box_limit`, `theorem1_count`, `LocalBound.sqrt_estimate` give the eventual bounds and the limit. |
| §1 | [Remove](ExceptionalSets/Remove.lean), [Transcendence](ExceptionalSets/Transcendence.lean), [LampGroup](ExceptionalSets/LampGroup.lean), [LampAction](ExceptionalSets/LampAction.lean) | Restriction to a smaller invariant domain, the field of rational functions, freeness and the countable exceptional set. |
| §4, (3) | [Move](ExceptionalSets/Move.lean), [Reverse](ExceptionalSets/Reverse.lean), [Select](ExceptionalSets/Select.lean), [Visits](ExceptionalSets/Visits.lean) | A list of isometries accounts for every time index of the word. Repetition and reversal keep the multiplicities. |
| Lemma 5 | [Piece](ExceptionalSets/Piece.lean), [Lift](ExceptionalSets/Lift.lean), [Commutator](ExceptionalSets/Commutator.lean), [Digit](ExceptionalSets/Digit.lean), [Correction](ExceptionalSets/Correction.lean), [Budget](ExceptionalSets/Budget.lean), [Layer](ExceptionalSets/Layer.lean), [Protect](ExceptionalSets/Protect.lean), [Scales](ExceptionalSets/Scales.lean) | The valuation increment, translations by commutators and partial corrections give the induction with all earlier restrictions. |
| §4.1, Lemma 5 across all scales | [History](ExceptionalSets/History.lean), [Script](ExceptionalSets/Script.lean), [Level](ExceptionalSets/Level.lean), [AllLevels](ExceptionalSets/AllLevels.lean), [StageCost](ExceptionalSets/StageCost.lean) | `coherent`, `Level.from_level`, `lemma5_full`, `stage_strict` and `layer_budget` give one sequence, the exact scale formula, the four ordered paths at every level, their inverse maps and the cost estimate. |
| §4, Haar average of (3) | [HaarAverage](ExceptionalSets/HaarAverage.lean) | `isometry_haar`, `Script.average` and `Level.haar_average` prove measure preservation, measurability, integrability and the stated average for every Borel target. |
| Lemma 6 | [StageCost](ExceptionalSets/StageCost.lean), [Charge](ExceptionalSets/Charge.lean), [Hit](ExceptionalSets/Hit.lean), [BallCost](ExceptionalSets/BallCost.lean) | The first sufficient precision controls the cost. The common refinement counts starts and the final word is globally a translation. |
| §4.3, Theorem 1 | [Gauge](ExceptionalSets/Gauge.lean), [CountableGauge](ExceptionalSets/CountableGauge.lean), [GaugeCost](ExceptionalSets/GaugeCost.lean), [Cylinders](ExceptionalSets/Cylinders.lean), [Dimension](ExceptionalSets/Dimension.lean), [GaugeTransfer](ExceptionalSets/GaugeTransfer.lean), [Conclusion](ExceptionalSets/Conclusion.lean) | Compactness gives the countable cover estimate. Pullback and Hausdorff measure give the full patch statement in `theorem1`. |
| §5 | [Graphs](ExceptionalSets/Graphs.lean), [UnitTail](ExceptionalSets/UnitTail.lean), [UnitStage](ExceptionalSets/UnitStage.lean), [UnitExample](ExceptionalSets/UnitExample.lean) | Finite connected components, the tail relation, the integer segment, the exceptional singleton and its finite waiting time. |

## Boundary checks

The audit tests the whole space and the empty set as potential blockers and shows that the identity multiplier fails binary separation at every power.

## Scope

Theorem 1 takes an exhaustion as in the statement. The project proves the action properties used in the introduction. The separate literature result guaranteeing an exhaustion is not used in the proof.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build ExceptionalSets
lake env lean --run ../../../tools/check_lean_imports.lean ExceptionalSets
lake env lean --run ../../../tools/check_lean.lean ExceptionalSets
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
