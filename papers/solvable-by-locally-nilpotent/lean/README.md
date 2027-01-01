# Lean proofs for *Borel actions of solvable-by-locally nilpotent groups are hyperfinite*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

All numbered results are proved without extra assumptions. This includes Theorems 7 and 16, which the text quotes from [RayjunWang/Solvable](https://github.com/RayjunWang/Solvable). The files in the folder `Printed` state each result as in the text, and the names give its number. Start with [Main](NilpotentQuotients/Printed/Main.lean) for Theorems 1, 2 and 27. For the definitions these files prove that Lean and the text mean the same.

**Three sets of files.** The folder `NilpotentQuotients` holds the files of this paper. The folder [solvable](solvable/README.md) holds RayjunWang’s Lean files under their [Apache License 2.0](solvable/LICENSE), with a list of our changes. The [Lean files of the paper on locally finite kernels](../../locally-finite-series/lean/README.md) supply condition (1), polynomial growth and the finite generation of subgroups. In the paper they are [W] and [LF].

**Not covered.** The reports on the literature in Sections 1 and 2 and the remarks in Section 10. Lean proves the statements about $\mathbb Z\wr U$ and $A_5\wr(\mathbb Z\wr U)$ on which the comparison in Section 2 rests. It does not prove what the other theorems say, the growth, Hirsch length and asymptotic dimension of $\mathbb Z\wr\mathbb Z$, or the theorem of Tits on linear groups.

## Proof map

The printed statements are in the namespace `NilpotentQuotients.Printed`. The last column says where the proof is. Names without a folder are in `NilpotentQuotients`. Files marked [W] are in `solvable`, with names in `SolvableHyperfinite`.

| Paper | Statement | Proof |
| --- | --- | --- |
| Section 1, terms and the two remarks on (1) | [Introduction](NilpotentQuotients/Printed/Introduction.lean): `hyperfinite_iff`, `local_iff`, `tower_iff`, `star_iff`, `condition1_fc`, `condition1_bound` | [Terms](NilpotentQuotients/Terms.lean), which defines `FCGroup`, `LocallyFiniteGroup`, `Growth` and `SlowSeries` |
| Section 2.1, the group $U$ | [Examples](NilpotentQuotients/Printed/Examples.lean): `admissible_iff`, `word_ring`, `group_U`, `U_union`, `U_properties` | [Words](NilpotentQuotients/Words.lean) |
| **Lemma 3** and the remark after it | `lemma3`, `lemma3_solvable` | [Words](NilpotentQuotients/Words.lean), `conj_co`, `trivial_of_conj`, `abelian_normal` |
| **Proposition 4** and Section 2.2 | `proposition4_1` to `proposition4_6`, `G_locallyFinite`, `G_union` | [Lamps](NilpotentQuotients/Lamps.lean), [Example](NilpotentQuotients/Example.lean) |
| **Proposition 5** | `proposition5_1` to `proposition5_4` | [Lamps](NilpotentQuotients/Lamps.lean), [Example](NilpotentQuotients/Example.lean) |
| **Lemma 6** | [Rules](NilpotentQuotients/Printed/Rules.lean): `lemma6` | [Centers](NilpotentQuotients/Centers.lean): `good_radii` for $K$, `sel_hit` and `sel_far` for the centers, `tint_ne` for the numbers, `packing` and `tint_lt` for their bound, `rule` |
| Section 3.2, names, charts, from the rule to a chart | `name_smul`, `valid_iff`, `extend_names`, `chart_from_rule` | [Charts](NilpotentQuotients/Charts.lean), which defines `IsChart`, and [W] [Names](solvable/SolvableProof/Names.lean) |
| Section 4.1 with (4) | `reads_iff`, `word_iff`, `rho_eq`, `shorter_colors` | [W] [PaletteCompression](solvable/MetabelianProof/PaletteCompression.lean), [PaletteLocality](solvable/MetabelianProof/PaletteLocality.lean) |
| Section 4.2, lengths, (5), (K1), (K2), (6) | `length_iff`, `length_exists`, `band_eq`, `equation5`, `k1_iff`, `colors_iff`, `tractable_iff` | [W] [Bands](solvable/SolvableProof/Bands.lean), [Kernel](solvable/SolvableProof/Kernel.lean) |
| **Theorem 7** | `theorem7` | [W] [Grid](solvable/SolvableProof/Grid.lean), `Grid.grid` |
| **Proposition 8** | `proposition8` | [W] [Packing](solvable/SolvableProof/Packing.lean): `colors_start` and `colors_step` for the start and the step. [PaletteScale](solvable/MetabelianProof/PaletteScale.lean) and [PaletteRadius](solvable/MetabelianProof/PaletteRadius.lean) for the number of colors. [Kernel](solvable/SolvableProof/Kernel.lean), `Kernel.of_comm`, for the end |
| **Lemma 9** | `lemma9` | [Pieces](NilpotentQuotients/Pieces.lean), `finite_grid` |
| **Lemma 10** | `F_eq`, `lemma10` | [Window](NilpotentQuotients/Window.lean): `rank` and `initial` for the first term, `reduce` and `descend` for fewer colors, `successor` for the next term with (9), `along` for limit terms, `palette` for the end |
| **Proposition 11** | `proposition11` | [Kernels](NilpotentQuotients/Kernels.lean), `kernel_mild` |
| **Lemma 12** | `lemma12` | [Factors](NilpotentQuotients/Factors.lean), `finite_commutator` and `neumann`. [Chains](NilpotentQuotients/Chains.lean), `cut`, `mild_fc`, `refine` |
| Section 5.1, records and their comparison | [Records](NilpotentQuotients/Printed/Records.lean): `system_iff`, `opening_iff`, `reach_least`, `approx_iff`, `cost_iff`, `cost_zero` | [W] [Records](solvable/SolvableProof/Records.lean), [System](solvable/SolvableProof/System.lean) |
| **Lemma 13** with (10), the relation $E$ | `lemma13`, `relation_E`, `relation_E_borel` | [W] [Records](solvable/SolvableProof/Records.lean), [Transport](solvable/SolvableProof/Transport.lean), [System](solvable/SolvableProof/System.lean) |
| **Lemma 14** | `lemma14` | [W] [Orbit](solvable/SolvableProof/Orbit.lean) |
| **Lemma 15**, small sets, regular records | `small_iff`, `lemma15_1_2`, `lemma15_3`, `lemma15_4`, `regular_iff` | [W] [Tower](solvable/SolvableProof/Tower.lean), [Small](solvable/SolvableProof/Small.lean) |
| **Theorem 16** | `theorem16` | [W] [Transfer](solvable/SolvableProof/Transfer.lean), `Sys.transfer` |
| **Proposition 17**, families | `family_iff`, `proposition17` | [Cells](NilpotentQuotients/Cells.lean), `cells`. [W] [Scene](solvable/SolvableProof/Scene.lean), [Realize](solvable/SolvableProof/Realize.lean), [FinalCell](solvable/SolvableProof/FinalCell.lean) |
| **Proposition 18**, homes, (11) | `home_iff`, `ball_iff`, `test_iff`, `equation11`, `controls_iff`, `proposition18` | [W] [Home](solvable/SolvableProof/Home.lean), [Divide](solvable/SolvableProof/Divide.lean), [DivisionLayer](solvable/SolvableProof/DivisionLayer.lean) and [Division](solvable/SolvableProof/Division.lean), with `one_charge` and `Round.score_le` for (12) |
| **Lemma 19** | [Nilpotent](NilpotentQuotients/Printed/Nilpotent.lean): `number_least`, `lemma19` | [Returns](NilpotentQuotients/Returns.lean) |
| **Lemma 20** | `lemma20` | [Bands](NilpotentQuotients/Bands.lean) |
| **Proposition 21** with (13) | `allRegular_iff`, `proposition21` | [FirstStep](NilpotentQuotients/FirstStep.lean): `Tame` is (13), `tame_target` the costs in $T_n$, `stage` the families of one stage, `tame_controls` the control |
| **Proposition 22** | `proposition22` | [Tests](NilpotentQuotients/Tests.lean) and the files [W] in the next seven rows |
| Section 7.1, (14), (15) | | [W] [Slots](solvable/SolvableProof/Slots.lean) |
| Section 7.2, (R1) to (R5), (16) | | [W] [Panel](solvable/SolvableProof/Panel.lean), [ParallelView](solvable/SolvableProof/ParallelView.lean), [SlotCell](solvable/SolvableProof/SlotCell.lean), [Project](solvable/SolvableProof/Project.lean), [HorizontalTrial](solvable/SolvableProof/HorizontalTrial.lean) |
| Section 7.3, (17), (18) | | [W] [States](solvable/SolvableProof/States.lean), [Advance](solvable/SolvableProof/Advance.lean) |
| Section 7.4 | | [W] [Days](solvable/SolvableProof/Days.lean), [Runs](solvable/SolvableProof/Runs.lean) |
| Section 7.5 | | [W] [Grouping](solvable/SolvableProof/Grouping.lean), [Permanence](solvable/SolvableProof/Permanence.lean), [Live](solvable/SolvableProof/Live.lean), [Quotient](solvable/SolvableProof/Quotient.lean) |
| Section 7.6 | | [W] [Targets](solvable/SolvableProof/Targets.lean) |
| Section 7.7 | | [W] [Forced](solvable/SolvableProof/Forced.lean), [Tests](NilpotentQuotients/Tests.lean) |
| Section 8.1, **Lemma 23** | [Merging](NilpotentQuotients/Printed/Merging.lean): `sigma_mul`, `bounded_over`, `lemma23` | [W] [Layout](solvable/SolvableProof/Layout.lean) for the choices before the moves, [Detection](solvable/SolvableProof/Detection.lean) for (c), [Stations](solvable/SolvableProof/Stations.lean) and [Compare](solvable/SolvableProof/Compare.lean) for (d) and (e), [Old](solvable/SolvableProof/Old.lean), [Extra](solvable/SolvableProof/Extra.lean) and [Combine](solvable/SolvableProof/Combine.lean) for the new chart |
| Section 8.2, tasks | `marks_iff`, `task_iff`, `solution_iff`, `covers_iff`, `separates_iff`, `cut_task`, `more_task`, `tag_iff`, `maximum_tag`, `bornology_iff`, `playable_zero`, `playable_succ` | [W] [Jobs](solvable/SolvableProof/Jobs.lean), [Admissible](solvable/SolvableProof/Admissible.lean), [Walk](solvable/SolvableProof/Walk.lean) |
| **Proposition 24** | `path_iff`, `enumeration_iff`, `proposition24` | [W] [Substitution](solvable/SolvableProof/Substitution.lean), `simultaneous` |
| Its Step 1 | | [W] [Serial](solvable/SolvableProof/Serial.lean), [Numbering](solvable/SolvableProof/Numbering.lean), [Planning](solvable/SolvableProof/Planning.lean), [Responses](solvable/SolvableProof/Responses.lean), [Substitution](solvable/SolvableProof/Substitution.lean) |
| Its Step 2, (h1) to (h3), (20) | | [W] [Speed](solvable/SolvableProof/Speed.lean), [Schedule](solvable/SolvableProof/Schedule.lean), [Trials](solvable/SolvableProof/Trials.lean), [TrialPath](solvable/SolvableProof/TrialPath.lean), [Choice](solvable/SolvableProof/Choice.lean), [Visits](solvable/SolvableProof/Visits.lean), [Eliminate](solvable/SolvableProof/Eliminate.lean) |
| **Proposition 25** with (21) | `proposition25` | [Descent](NilpotentQuotients/Descent.lean), `rounds_end`, `rounds_step`, `descent`. [W] [Ready](solvable/SolvableProof/Ready.lean), [Descent](solvable/SolvableProof/Descent.lean), [Terminal](solvable/SolvableProof/Terminal.lean) |
| **Proposition 26** | `proposition26` | [Merging](NilpotentQuotients/Merging.lean), `linked_target`, `small` |
| **Theorem 27** | [Main](NilpotentQuotients/Printed/Main.lean): `theorem27` | [Induction](NilpotentQuotients/Induction.lean), `step`, `chain` |
| **Theorem 2**, also for free actions | `theorem2`, `theorem2_free` | [Induction](NilpotentQuotients/Induction.lean), `finite_classes`, `free_classes` |
| **Theorem 1** | `theorem1` | [Induction](NilpotentQuotients/Induction.lean), `solvable_by_local` |

[Audit](NilpotentQuotients/Audit.lean) applies the theorems to groups that Section 2 does not reach: a finite kernel that is not solvable, $n=0$, solvable groups, and a free action. It also builds a chart with Lemma 23.

## Bookkeeping

The paper and the Lean files use the same constructions, cases and constants. The paper quotes Theorems 7 and 16, so their proofs are in the Lean files only. The following differences are bookkeeping.

**Groups, chains and series.** Groups and spaces are in `Type`. A chain $N_0\ge\cdots\ge N_n=1$ is a decreasing sequence indexed by all natural numbers, which stays at 1. The ordinals up to $\theta$ are a well-ordered type with a first and a last element. The letters $x_1,x_2,\ldots$ are the numbers $0,1,\ldots$, and the ring of words has a unit, the empty word. `Factors.refine` makes two factors out of every factor at once, and one of them may be trivial. `Passes` allows us to take the last factor in $\Gamma$ instead of $\Gamma/1$.

**Families and charts.** A family is a symmetric and transitive Borel relation, and its domain consists of the points that are related to themselves. In the charts of [W] the condition (3) is replaced by equal values of the name at the two representatives. `chart` and `typed` in [Cells](NilpotentQuotients/Cells.lean) translate between the two forms, with more tests in the second direction. The last set in Lemma 6 is never used when $f$ detects $T$, so its representatives are not fixed there.

**Numbers.** The return number $m_H(x)$ is 0 if no bound exists. In some places a sum stands for the largest of several numbers. Where the text takes the first of finitely many elements in a fixed order, Lean sometimes takes another choice that is computed in the same way.

**Paths and cells.** A path has exactly $l$ steps, and shorter ones are filled up with steps $(y,1,y)$. In the last step of Proposition 25 the relation $Z_i\cap H_m$ is part of the construction of the cells, while the text divides the cells afterwards.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build NilpotentQuotients SolvableHyperfinite
lake env lean --run ../../../tools/check_lean_imports.lean NilpotentQuotients
lake env lean --run ../../../tools/check_lean.lean NilpotentQuotients FiniteSeries SolvableProof MetabelianProof Definitions
```

The target `SolvableHyperfinite` builds RayjunWang’s theorem for solvable groups as well. The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.

The files in [solvable](solvable/README.md) are adapted from RayjunWang’s proof under the Apache License 2.0. Their [license](solvable/LICENSE) is beside them.
