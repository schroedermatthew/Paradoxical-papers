# Lean proofs for *Borel actions of solvable-by-locally polycyclic groups are hyperfinite*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

All numbered results are proved without extra assumptions. This includes Theorems 6 and 20, which the text quotes from [RayjunWang/Solvable](https://github.com/RayjunWang/Solvable). The files in the folder `Printed` state each result as in the text, and the names give its number. Start with [Main](PolycyclicQuotients/Printed/Main.lean) for Theorems 1, 2 and 30 and Corollary 31. For the definitions these files prove that Lean and the text mean the same.

**Three sets of files.** The folder `PolycyclicQuotients` holds the files of this paper. The folder [solvable](solvable/README.md) holds RayjunWang’s Lean files under their [Apache License 2.0](solvable/LICENSE), with a list of our changes. The [Lean files of the paper on locally finite kernels](../../locally-finite-series/lean/README.md) supply the definition of a hyperfinite action and condition (1) with its basic properties. In the paper these two sources are [W] and [LF].

**Not covered.** The reports on the literature in Sections 1 and 2 and the remarks in Section 11. Lean proves the statements about $\mathbb Z\wr V$, $A_5\wr(\mathbb Z\wr V)$ and $\mathbb Z\wr(S\wr V)$ on which the comparison in Section 2 rests. It does not prove what the other theorems say, the growth, Hirsch length and asymptotic dimension of $\mathbb Z\wr\mathbb Z$, or the theorem of Tits on linear groups. Two remarks in Section 1 are not covered either: that the groups of finite Hirsch length defined there are the virtually solvable ones, and the example $\mathbb Z[1/2]\rtimes\mathbb Z$.

RayjunWang’s theorem for all countable amenable groups, [W3] in the paper, is not used in these files.

## Proof map

The printed statements are in the namespace `PolycyclicQuotients.Printed`. The last column says where the proof is. Names without a folder are in `PolycyclicQuotients`. Files marked [W] are in `solvable`, with names in `SolvableHyperfinite`.

| Paper | Statement | Proof |
| --- | --- | --- |
| Section 1, terms and the two remarks on (1) | [Introduction](PolycyclicQuotients/Printed/Introduction.lean): `hyperfinite_iff`, `polycyclic_iff`, `virtually_polycyclic_iff`, `local_iff`, `RationalRank`, `finite_hirsch_iff`, `polycyclic_hirsch`, `local_hirsch_iff`, `tower_iff`, `star_iff`, `condition1_fc`, `condition1_bound` | [Polycyclic](PolycyclicQuotients/Polycyclic.lean) and [Terms](PolycyclicQuotients/Terms.lean), which defines `FCGroup`, `LocallyFiniteGroup`, `Growth` and `SlowSeries` |
| Section 2.1, the groups $U$ and $V$ | [Examples](PolycyclicQuotients/Printed/Examples.lean): `admissible_iff`, `word_ring`, `group_U`, `U_union`, `epsilon`, `group_V`, `V_properties`, `local_nil_iff` | [Words](PolycyclicQuotients/Words.lean) for $U$. [Extension](PolycyclicQuotients/Extension.lean) for $V$: `stretch`, `torsion_free_V`, `D_polycyclic`, `local_V`, `W_not_nilpotent` |
| **Lemma 3** and the remark after it | `lemma3`, `lemma3_solvable` | [Words](PolycyclicQuotients/Words.lean), `conj_co`, `trivial_of_conj`. [Extension](PolycyclicQuotients/Extension.lean), `abelian_normal`, `solvable_normal` |
| **Proposition 4** and Section 2.2 | `proposition4_1` to `proposition4_6`, `G_locallyFinite`, `G_union` | [Lamps](PolycyclicQuotients/Lamps.lean), [Example](PolycyclicQuotients/Example.lean) |
| **Proposition 5** | `proposition5_1` to `proposition5_4` | [Lamps](PolycyclicQuotients/Lamps.lean), [Example](PolycyclicQuotients/Example.lean) |
| End of Section 2.3, the group $\mathbb Z\wr(S\wr V)$ | `finitary_iff`, `middle_factor` | [Example](PolycyclicQuotients/Example.lean): `finitary` is $S$, `finitary_local`, `finitary_lamps`, `middle_embeds` |
| Section 3.1, names for pairs $(L,K)$ | [Charts](PolycyclicQuotients/Printed/Charts.lean): `name_smul`, `valid_iff`, `detects_iff`, `names_of_points`, `names_from_cosets`, `extend_names` | [Rules](PolycyclicQuotients/Rules.lean), `valid_name` and `valid_point`. [W] [Names](solvable/SolvableProof/Names.lean) |
| Section 3.2, charts with (2), the remark on centers, changes of a chart | `same_center`, `chart_smaller`, `chart_tests`, `chart_join`, `chart_restrict` | [Charts](PolycyclicQuotients/Charts.lean), which defines `IsChart` |
| Section 4.1 with (3) | `reads_iff`, `word_iff`, `rho_eq`, `shorter_colors` | [W] [PaletteCompression](solvable/MetabelianProof/PaletteCompression.lean), [PaletteLocality](solvable/MetabelianProof/PaletteLocality.lean) |
| Section 4.2, lengths, (4), (K1), $k(D)$, (K2), (5) | `length_iff`, `length_exists`, `band_eq`, `equation4`, `k1_iff`, `size_least`, `colors_iff`, `tractable_iff` | [W] [Bands](solvable/SolvableProof/Bands.lean), [Kernel](solvable/SolvableProof/Kernel.lean) |
| **Theorem 6** | `theorem6` | [W] [Grid](solvable/SolvableProof/Grid.lean), `Grid.grid`. [Polycyclic](PolycyclicQuotients/Polycyclic.lean), `rank_le`, for the rational rank |
| **Proposition 7** | `proposition7` | [W] [Packing](solvable/SolvableProof/Packing.lean): `colors_start` and `colors_step` for the start and the step. [PaletteScale](solvable/MetabelianProof/PaletteScale.lean) and [PaletteRadius](solvable/MetabelianProof/PaletteRadius.lean) for the number of colors. [Kernel](solvable/SolvableProof/Kernel.lean), `Kernel.of_comm`, for the end |
| **Lemma 8** | `lemma8` | [Pieces](PolycyclicQuotients/Pieces.lean), `finite_grid` |
| **Lemma 9** | `F_eq`, `lemma9` | [Window](PolycyclicQuotients/Window.lean): `rank` and `initial` for the first term, `reduce` and `descend` for fewer colors, `successor` for the next term with (8), `along` for limit terms, `palette` for the end |
| **Proposition 10** | `proposition10` | [Kernels](PolycyclicQuotients/Kernels.lean), `kernel_mild` |
| **Lemma 11** | `lemma11` | [Factors](PolycyclicQuotients/Factors.lean), `finite_commutator` and `neumann`. [Chains](PolycyclicQuotients/Chains.lean), `cut`, `mild_fc`, `refine` |
| Section 5.1, **Lemma 13** | [Polycyclic](PolycyclicQuotients/Printed/Polycyclic.lean): `sigma_mul`, `bounded_over`, `lemma13` | [Passage](PolycyclicQuotients/Passage.lean), `passage`. [W] [Layout](solvable/SolvableProof/Layout.lean) for the choices before the moves, [Detection](solvable/SolvableProof/Detection.lean) for (c), [Stations](solvable/SolvableProof/Stations.lean) and [Compare](solvable/SolvableProof/Compare.lean) for (d) and (e), [Old](solvable/SolvableProof/Old.lean), [Extra](solvable/SolvableProof/Extra.lean) and [Combine](solvable/SolvableProof/Combine.lean) for the new chart |
| **Proposition 14** and the remark after it | `proposition14`, `free_remark` | [Single](PolycyclicQuotients/Single.lean): `finite_charts` for $H/M_0$, `lift_charts` for one step, `one_subgroup`. [Rules](PolycyclicQuotients/Rules.lean), `free_charts` |
| Section 5.3, rules with (10) | `rule_iff` | [Rules](PolycyclicQuotients/Rules.lean), which defines `Rule` |
| **Lemma 15** | `lemma15` | [Rules](PolycyclicQuotients/Rules.lean), `recolor` for more values, `near` |
| **Lemma 16** with (11) | `lemma16` | [Rules](PolycyclicQuotients/Rules.lean), `merge` |
| **Theorem 12** | `theorem12` | [Rules](PolycyclicQuotients/Rules.lean): `subgroup_wf` for chains of subgroups, `all_rules` for the induction, `Rule.chart` for the end, `charts`. [Polycyclic](PolycyclicQuotients/Polycyclic.lean), `all_fg`, `finiteHirsch` |
| Section 6.1, records and their comparison | [Records](PolycyclicQuotients/Printed/Records.lean): `system_iff`, `opening_iff`, `reach_least`, `approx_iff`, `cost_iff`, `cost_zero` | [W] [Records](solvable/SolvableProof/Records.lean), [System](solvable/SolvableProof/System.lean) |
| **Lemma 17** with (12), the relation $E$ | `lemma17`, `relation_E`, `relation_E_borel` | [W] [Records](solvable/SolvableProof/Records.lean), [Transport](solvable/SolvableProof/Transport.lean), [System](solvable/SolvableProof/System.lean) |
| **Lemma 18** | `lemma18` | [W] [Orbit](solvable/SolvableProof/Orbit.lean) |
| **Lemma 19**, small sets, regular records | `small_iff`, `lemma19_1_2`, `lemma19_3`, `lemma19_4`, `regular_iff` | [W] [Tower](solvable/SolvableProof/Tower.lean), [Small](solvable/SolvableProof/Small.lean) |
| **Theorem 20** | `theorem20` | [W] [Transfer](solvable/SolvableProof/Transfer.lean), `Sys.transfer` |
| **Proposition 21**, families | `family_iff`, `proposition21` | [Cells](PolycyclicQuotients/Cells.lean), `cells`. [W] [Scene](solvable/SolvableProof/Scene.lean), [Realize](solvable/SolvableProof/Realize.lean), [FinalCell](solvable/SolvableProof/FinalCell.lean) |
| **Proposition 22**, homes, (13) | `home_iff`, `ball_iff`, `test_iff`, `equation13`, `controls_iff`, `proposition22` | [W] [Home](solvable/SolvableProof/Home.lean), [Divide](solvable/SolvableProof/Divide.lean), [DivisionLayer](solvable/SolvableProof/DivisionLayer.lean) and [Division](solvable/SolvableProof/Division.lean), with `one_charge` and `Round.score_le` for (14) |
| **Lemma 23** | [Quotient](PolycyclicQuotients/Printed/Quotient.lean): `number_least`, `lemma23` | [Returns](PolycyclicQuotients/Returns.lean) |
| **Lemma 24** | `lemma24` | [Bands](PolycyclicQuotients/Bands.lean) |
| **Proposition 25** with (15) | `allRegular_iff`, `proposition25` | [FirstStep](PolycyclicQuotients/FirstStep.lean): `Tame` is (15), `tame_target` the costs in $T_n$, `stage` the families of one stage, `tame_controls` the control |
| **Proposition 26** | `proposition26` | [Tests](PolycyclicQuotients/Tests.lean) and the files [W] in the next seven rows |
| Section 8.1, (16), (17) | | [W] [Slots](solvable/SolvableProof/Slots.lean) |
| Section 8.2, (R1) to (R5), (18) | | [W] [Panel](solvable/SolvableProof/Panel.lean), [ParallelView](solvable/SolvableProof/ParallelView.lean), [SlotCell](solvable/SolvableProof/SlotCell.lean), [Project](solvable/SolvableProof/Project.lean), [HorizontalTrial](solvable/SolvableProof/HorizontalTrial.lean) |
| Section 8.3, (19), (20) | | [W] [States](solvable/SolvableProof/States.lean), [Advance](solvable/SolvableProof/Advance.lean) |
| Section 8.4 | | [W] [Days](solvable/SolvableProof/Days.lean), [Runs](solvable/SolvableProof/Runs.lean) |
| Section 8.5 | | [W] [Grouping](solvable/SolvableProof/Grouping.lean), [Permanence](solvable/SolvableProof/Permanence.lean), [Live](solvable/SolvableProof/Live.lean), [Quotient](solvable/SolvableProof/Quotient.lean) |
| Section 8.6 | | [W] [Targets](solvable/SolvableProof/Targets.lean) |
| Section 8.7 | | [W] [Forced](solvable/SolvableProof/Forced.lean), [Tests](PolycyclicQuotients/Tests.lean) |
| Section 9.1, tasks | [Merging](PolycyclicQuotients/Printed/Merging.lean): `marks_iff`, `task_iff`, `solution_iff`, `covers_iff`, `separates_iff`, `cut_task`, `more_task`, `tag_iff`, `maximum_tag`, `bornology_iff`, `playable_zero`, `playable_succ` | [W] [Jobs](solvable/SolvableProof/Jobs.lean), [Admissible](solvable/SolvableProof/Admissible.lean), [Walk](solvable/SolvableProof/Walk.lean) |
| **Proposition 27** | `path_iff`, `enumeration_iff`, `proposition27` | [W] [Substitution](solvable/SolvableProof/Substitution.lean), `simultaneous` |
| Its Step 1 | | [W] [Serial](solvable/SolvableProof/Serial.lean), [Numbering](solvable/SolvableProof/Numbering.lean), [Planning](solvable/SolvableProof/Planning.lean), [Responses](solvable/SolvableProof/Responses.lean), [Substitution](solvable/SolvableProof/Substitution.lean) |
| Its Step 2, (h1) to (h3), (21) | | [W] [Speed](solvable/SolvableProof/Speed.lean), [Schedule](solvable/SolvableProof/Schedule.lean), [Trials](solvable/SolvableProof/Trials.lean), [TrialPath](solvable/SolvableProof/TrialPath.lean), [Choice](solvable/SolvableProof/Choice.lean), [Visits](solvable/SolvableProof/Visits.lean), [Eliminate](solvable/SolvableProof/Eliminate.lean) |
| **Proposition 28** with (B) and (22) | `proposition28`, with `CondB` for (B) and `ChartsFor` for the charts | [Descent](PolycyclicQuotients/Descent.lean): `Lifts` is (B), `Lifts.tag` gives the tag, `rounds_step` the first passages, `rounds_last` the last passage, `descent` the conclusion. [W] [Ready](solvable/SolvableProof/Ready.lean), [Descent](solvable/SolvableProof/Descent.lean), [Terminal](solvable/SolvableProof/Terminal.lean) |
| **Proposition 29** and the remark after it | `proposition29`, `charts_polycyclic`, `charts_hirsch` | [Merging](PolycyclicQuotients/Merging.lean), `linked_target`, `small` |
| **Theorem 30** | [Main](PolycyclicQuotients/Printed/Main.lean): `theorem30` | [Induction](PolycyclicQuotients/Induction.lean): `Holds.quotient` for the group $\Gamma/A$, `step`, `chain` |
| **Theorem 2**, also for free actions | `theorem2`, `theorem2_free` | [Induction](PolycyclicQuotients/Induction.lean): `tractable_chain` inserts the subgroups of Lemma 11, `finite_classes`, `free_classes` |
| **Theorem 1** | `theorem1` | [Induction](PolycyclicQuotients/Induction.lean), `solvable_by_local` |
| **Corollary 31** | `corollary31` | [Wreath](PolycyclicQuotients/Wreath.lean): `Chained` is “has a chain”, `Chained.lift` and `Chained.solvable` for extensions, `wreath_growth` for the bound of $\lvert D_i\rvert$, `Chained.wreath`, `IteratedWreath` |

[Audit](PolycyclicQuotients/Audit.lean) proves that locally virtually nilpotent groups and locally finite groups are locally virtually polycyclic. It applies the theorems to groups that Section 2 does not reach: a finite kernel that is not solvable, an iterated wreath product, $n=0$, solvable groups, and two free actions. One of them has the quotient $\mathbb Z/2\wr\mathbb Z$, which is of finite Hirsch length and not virtually polycyclic. The file also builds a chart with Lemma 13.

## Bookkeeping

The paper and the Lean files use the same constructions, cases and constants. The paper quotes Theorems 6 and 20, so their proofs are in the Lean files only. The following differences are bookkeeping.

**Groups, chains and series.** Groups and spaces are in `Type`. A chain $N_0\ge\cdots\ge N_n=1$ is a decreasing sequence indexed by all natural numbers, which stays at 1. The ordinals up to $\theta$ are a well-ordered type with a first and a last element. The letters $x_1,x_2,\ldots$ are the numbers $0,1,\ldots$, and the ring of words has a unit, the empty word. `Polycyclic` is defined by adding one cyclic factor at a time, and `polycyclic_iff` compares it with series. The proofs use the rational rank as a bound: any $d+1$ elements are dependent. `Factors.refine` makes two factors out of every factor at once, and one of them may be trivial. The descent takes the last factor as a subgroup of $\Gamma$ instead of $\Gamma/1$, and `kernel_last` compares the two.

**Families and charts.** A family is a symmetric and transitive Borel relation, and its domain consists of the points that are related to themselves. The files in `solvable` write $K',K$ for the pair $(L,K)$. `chart` and `typed` in [Cells](PolycyclicQuotients/Cells.lean) translate between `IsChart` and the charts of [W], in which the maps are defined for all names. `Rule` is defined with points, as in (10), and `rule_iff` gives the definition with names. So the proof of Lemma 15 in Lean speaks about the name of a point and its stabilizer $K'$.

**Numbers.** The return number $m_H(x)$ is 0 if no bound exists. In some places a sum stands for the largest of several numbers. Where the text takes the first of finitely many elements in a fixed order, Lean sometimes takes another choice that is computed in the same way.

**Paths and cells.** A path has exactly $l$ steps, and shorter ones are filled up with steps $(y,1,y)$. In the last passage of Proposition 28 the relation $Z_i\cap H_m$ is part of the construction of the cells, while the text divides the cells afterwards. The text defines the groups $L_x$ for all passages. Lean uses them in the last passage only, where they are needed.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build PolycyclicQuotients SolvableHyperfinite
lake env lean --run ../../../tools/check_lean_imports.lean PolycyclicQuotients
lake env lean --run ../../../tools/check_lean.lean PolycyclicQuotients FiniteSeries SolvableProof MetabelianProof Definitions
```

The target `SolvableHyperfinite` builds RayjunWang’s theorem for solvable groups as well. The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.

The files in [solvable](solvable/README.md) are adapted from RayjunWang’s proof under the Apache License 2.0. Their [license](solvable/LICENSE) is beside them.
