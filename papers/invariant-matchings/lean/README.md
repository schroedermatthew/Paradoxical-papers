# Lean proofs for *Matching Spectra of Minimal Cantor Forests with an Invariant Probability*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

- [ColorGraph.lean](../../one-sided-matchings/lean/Paper3/ColorGraph.lean) and [Basic.lean](../../one-sided-matchings/lean/Paper3/Basic.lean) of Paper 3 contain the definitions of Section 1.1.
- [TheoremA.lean](Paper11/TheoremA.lean) states Theorem A and the two corollaries. [Realization.lean](Paper11/Realization.lean) lists in `Realizes` everything that the construction provides, and joins the cases q = 1 and q > 1.
- [Space.lean](Paper11/Space.lean), [StageOne.lean](Paper11/StageOne.lean), [StageTwo.lean](Paper11/StageTwo.lean) and [StageThree.lean](Paper11/StageThree.lean) build the forest Y of Section 7. [Star.lean](Paper11/Star.lean), [StarSpace.lean](Paper11/StarSpace.lean) and [StarEdges.lean](Paper11/StarEdges.lean) build the graph with the arms.
- [Examples.lean](Paper11/Examples.lean) contains the two examples of Section 1.
- [Audit.lean](Paper11/Audit.lean) lists the axioms behind each main statement.

The graphs are built from matchings with names. A matching is an involution of the whole vertex set together with the clopen set that it moves (`Sys`). A new matching between two disjoint clopen sets is stored as one map that exchanges them (`IsSwap`). `Paint` turns a finite system of named matchings into a colored graph in the sense of Paper 3.

## Paper and Lean

| Paper 11 | Lean | File |
|---|---|---|
| **Section 1** | | |
| 1.1, graphs, forests, dense components, Cantor spaces, Baire class one | `ColorGraph`, `IsForest`, `Regular`, `Minimal`, `IsCantor`, `BaireOne` | [Paper 3, ColorGraph](../../one-sided-matchings/lean/Paper3/ColorGraph.lean) |
| 1.1, matchings, the six spectra, invariant probability, full support | `clopenSide`, `clopenPerfect`, `borelSide`, `borelPerfect`, `baireSide`, `bairePerfect`, `InvariantProb`, `HasFullSupportInvariantProb` | [Paper 3, Basic](../../one-sided-matchings/lean/Paper3/Basic.lean) |
| **Theorem A** | `Admissible`, `theoremA`, `theoremA_realization` | [LemmaOne](Paper11/LemmaOne.lean), [TheoremA](Paper11/TheoremA.lean) |
| the color bound | `one_mem_of_colors`, `colors_sharp` | [TheoremA](Paper11/TheoremA.lean) |
| **Corollary B** | `corollaryB` | [TheoremA](Paper11/TheoremA.lean) |
| **Corollary C** | `corollaryC` | [TheoremA](Paper11/TheoremA.lean) |
| the opening example, with its loads in Section 12 | `opening_admissible`, `opening_example` | [Examples](Paper11/Examples.lean) |
| the example in degree three | `degree_three_admissible`, `degree_three_example` | [Examples](Paper11/Examples.lean) |
| **Section 2** | | |
| 2.1, loads and matchings | `clopenSide_iff`, `borelSide_iff`, `perfect_iff` | [ElementaryRules](Paper11/ElementaryRules.lean) |
| 2.1, addition, unit loads, the complement rule, B = B₀ ∩ B₁ | `addition`, `complement_rule`, `borelPerfect_inter` | [ElementaryRules](Paper11/ElementaryRules.lean) |
| 2.2, the Borel measure and its invariance | `exists_extension`, `preserved_of_extension`, `measure_turn` | [Necessity](Paper11/Necessity.lean) |
| 2.2, full support, mass 1/2 of each side, unused target mass | `full_support_of_minimal`, `measure_side`, `ae_used` | [Necessity](Paper11/Necessity.lean) |
| 2.2, the necessary conditions | `necessary` | [Necessity](Paper11/Necessity.lean) |
| **Lemma 1** | `lemma1` | [LemmaOne](Paper11/LemmaOne.lean) |
| finite generators, the choice of m | `closure_genVec`, `exists_depth`, `exists_par` | [LemmaOne](Paper11/LemmaOne.lean) |
| **Section 3** | | |
| **Lemma 2** | `lemma2`, `lemma2_last` | [TableTest](Paper11/TableTest.lean) |
| 3.2, the table from the edge games | `Table`, `exists_table` | [TableTest](Paper11/TableTest.lean) |
| 3.2, the estimates for the sums X_j and Y_j | `level_estimates`, `Table.full_sums` | [TableNumbers](Paper11/TableNumbers.lean), [TableTest](Paper11/TableTest.lean) |
| 3.2, the individual stars, the exclusion of the missing counts | `Table.x0_le_y0`, `Table.x0_source`, `source_test` | [TableTest](Paper11/TableTest.lean) |
| 3.2, the numbers in Figure 1 | `figure1` | [Statements](Paper11/Statements.lean) |
| 3.2, the endpoint | `endpoint`, `endpoint_table`, `endpoint_monoids`, `endpoint_sharp` | [TableNumbers](Paper11/TableNumbers.lean), [Endpoint](Paper11/Endpoint.lean) |
| 3.2, the marks and the blocks | `Mk`, `Near`, `exists_row_of_near` | [MarkPoints](Paper11/MarkPoints.lean), [Dress](Paper11/Dress.lean) |
| **Section 4** | | |
| charges and their integrals | `Charge`, `Charge.int` | [Charge](Paper11/Charge.lean) |
| 4.1, filling pairs, rules 1 to 3, finite unions | `FillsOn`, `FillsOn.split`, `FillsOn.exists_homeo`, `FillsOn.sub_dirac`, `FillsOn.iUnion` | [Fill](Paper11/Fill.lean), [FillHomeo](Paper11/FillHomeo.lean) |
| **Lemma 3** | `Base`, `lemma3`, `Base.no_periodic` | [LemmaThree](Paper11/LemmaThree.lean) |
| Lemma 3, the field, the Stone space, minimality, filling | `Numbers`, `Line`, `dense_orbit`, `Numbers.exch_vec` | [Numbers](Paper11/Numbers.lean), [StoneLine](Paper11/StoneLine.lean), [Kronecker](Paper11/Kronecker.lean), [TorusCover](Paper11/TorusCover.lean) |
| **Lemma 4** | `lemma4` | [LemmaFour](Paper11/LemmaFour.lean) |
| **Lemma 5** | `Sys.lemma5` | [LemmaFive](Paper11/LemmaFive.lean) |
| Lemma 5, avoiding a finite list | `exists_flow`, `exists_avoiding` | [Hall](Paper11/Hall.lean), [Avoid](Paper11/Avoid.lean) |
| Lemma 5, eliminating one length | `Sys.sep_local`, `Sys.exists_cell`, `Sys.noCyc_step` | [Separation](Paper11/Separation.lean), [OneCell](Paper11/OneCell.lean), [LemmaFive](Paper11/LemmaFive.lean) |
| finite products of spaces of maps | `dense_family`, `forest_eq_iInter` | [Families](Paper11/Families.lean) |
| **Section 5** | | |
| the space D and its topology | `D`, `D.shift`, `D.A`, `topology_D` | [DSpace](Paper11/DSpace.lean), [DBases](Paper11/DBases.lean), [Statements](Paper11/Statements.lean) |
| **Lemma 6** | `lemma6_one`, `lemma6_two`, `lemma6_three` | [Statements](Paper11/Statements.lean), [DCount](Paper11/DCount.lean), [LemmaSix](Paper11/LemmaSix.lean) |
| **Section 6** | | |
| 6.1, the marked trees, old edges, φ, ι, the part Z_i | `Kind.H`, `Kind.old`, `Kind.forget`, `Kind.inf`, `Kind.zsetHomeo`, `Kind.mem_zset_of` | [Kinds](Paper11/Kinds.lean), [MarkedTrees](Paper11/MarkedTrees.lean) |
| 6.1, cells, slices, lifts | `Par.cell`, `Par.theta`, `Par.slice`, `Par.qset`, `Kind.lift` | [Params](Paper11/Params.lean), [PropSeven](Paper11/PropSeven.lean), [MarkedMeasure](Paper11/MarkedMeasure.lean) |
| **Proposition 7** | `Par.proposition7_one` to `Par.proposition7_five`, `total_mass` | [PropSeven](Paper11/PropSeven.lean), [Statements](Paper11/Statements.lean) |
| **Corollary 8** | `Par.corollary8`, `bracket_values` | [CorEight](Paper11/CorEight.lean), [MarkSums](Paper11/MarkSums.lean) |
| **Lemma 9** and the moves before it | `Par.lemma9`, `OrdList`, `transferStepPair`, `fullPlusDeficitWeight` | [LemmaNine](Paper11/LemmaNine.lean), [Paper 3, ChargesTransfer](../../one-sided-matchings/lean/Paper3/ChargesTransfer.lean), [Paper 3, ChargesDeficit](../../one-sided-matchings/lean/Paper3/ChargesDeficit.lean) |
| 6.3, the unmarked measure, formula (1) | `Par.base`, `Par.prop`, `Par.baseCharge_cell` | [UnmarkedMeasure](Paper11/UnmarkedMeasure.lean) |
| **Lemma 10** | `lemma10` | [Statements](Paper11/Statements.lean), [BlockWeights](Paper11/BlockWeights.lean) |
| 6.5, the random marks | `rows`, `prob_rows`, `Kind.draw`, `Kind.marked` | [RowProcess](Paper11/RowProcess.lean), [Dress](Paper11/Dress.lean), [MarkedMeasure](Paper11/MarkedMeasure.lean) |
| **Lemma 11** | `Kind.lemma11`, `law_rows_step` | [MarkedMeasure](Paper11/MarkedMeasure.lean), [RowTurn](Paper11/RowTurn.lean) |
| **Lemma 12** | `Kind.lemma12` | [MarkedMeasure](Paper11/MarkedMeasure.lean) |
| 6.6, rational and positive masses, large marks | `Kind.isRat_marked`, `Kind.marked_pos`, `Kind.exists_lift` | [EventMass](Paper11/EventMass.lean), [FarMarks](Paper11/FarMarks.lean) |
| **Section 7** | | |
| 7.1, the initial charge and the two sides | `Par.init_cell`, `Par.init_side`, `Par.sum_b`, `Par.baseCharge_side` | [TreeCharges](Paper11/TreeCharges.lean) |
| 7.1, the old part, lifts, formula (2) | `Frame.oldPair`, `Frame.fillsOn_oldPair`, `Frame.xxPair_lift` | [Space](Paper11/Space.lean), [Totals](Paper11/Totals.lean), [FanCharges](Paper11/FanCharges.lean) |
| 7.2, the new vertices and the table | `Frame.total_xx`, `Frame.total_ss`, `Frame.total_layer`, `Frame.total_xx_all`, `Frame.total_ss_all`, `Frame.sides` | [Totals](Paper11/Totals.lean) |
| **Lemma 13** | `Frame.lemma13` | [LemmaThirteen](Paper11/LemmaThirteen.lean), [Fans](Paper11/Fans.lean) |
| 7.4, stages 1, 2 and 3 | `Frame.forest_one`, `Frame.exists_infCell_homeo`, `Frame.exists_two`, `Frame.exists_join` | [ForestOne](Paper11/ForestOne.lean), [StageTwo](Paper11/StageTwo.lean), [StageThree](Paper11/StageThree.lean) |
| 7.4, formula (3), the colors | `Frame.Join.formula3`, `Frame.colOf`, `Frame.Join.paint` | [Preserved](Paper11/Preserved.lean), [JoinColors](Paper11/JoinColors.lean), [JoinGraph](Paper11/JoinGraph.lean) |
| **Section 8** | | |
| 8.1, degree and colors | `Frame.Join.regular`, `Frame.Join.isForest`, `Frame.isCantor_Y` | [Degrees](Paper11/Degrees.lean) |
| 8.2, the probability, density of the components | `Frame.Join.fullSupport`, `Frame.Join.minimal` | [Preserved](Paper11/Preserved.lean), [JoinMinimal](Paper11/JoinMinimal.lean) |
| 8.3, the clopen lists | `Paint.balance`, `Frame.Join.mem_of_clopen`, `Frame.genRecipe_sum` | [Balance](Paper11/Balance.lean), [ClopenLists](Paper11/ClopenLists.lean), [RecipeReg](Paper11/RecipeReg.lean) |
| 8.4, the finite Borel exclusions | `Frame.mem_of_borel_slice`, `Frame.Join.mem_of_borelSide` | [Exclusion](Paper11/Exclusion.lean), [OneLayer](Paper11/OneLayer.lean) |
| 8.5, the Borel covers | `Frame.flowRecipe`, `Frame.entry_sums`, `sum_resid`, `D.stay_zero`, `D.stay_one` | [SourceRule](Paper11/SourceRule.lean), [EntryLoads](Paper11/EntryLoads.lean), [Routes](Paper11/Routes.lean) |
| 8.5, any fixed residue, Figure 2 | `Par.entryFlow`, `figure2` | [EntryLoads](Paper11/EntryLoads.lean), [Statements](Paper11/Statements.lean) |
| the spectra for q = 1 | `Frame.Join.spectra` | [OneLayer](Paper11/OneLayer.lean) |
| **Section 9** | | |
| 9.1, the coefficients, formula (4), the groups | `coef`, `formula4`, `first_sum_of_vanishing`, `sum_coef_group`, `witness`, `one_group` | [StarNumbers](Paper11/StarNumbers.lean), [Statements](Paper11/Statements.lean) |
| 9.2, the layers and the step | `Frame.turnK`, `Frame.turnK_round`, `Frame.turnK_minimal` | [StageOne](Paper11/StageOne.lean), [JoinMinimal](Paper11/JoinMinimal.lean) |
| 9.2, the reserved pieces, formula (5), Figure 3 | `Reserve`, `Reserve.value_true`, `Reserve.value_false`, `figure3` | [Reserve](Paper11/Reserve.lean), [Statements](Paper11/Statements.lean) |
| 9.3, the closed set F, all choices together | `exists_thick`, `Star`, `exists_star` | [Thick](Paper11/Thick.lean), [Star](Paper11/Star.lean) |
| **Lemma 14**, (6) | `lemma14`, `NewCoord` | [LemmaFourteen](Paper11/LemmaFourteen.lean), [Requests](Paper11/Requests.lean) |
| (7) | `NewCoord.tInt_univ`, `NewCoord.formula7` | [LemmaFourteen](Paper11/LemmaFourteen.lean) |
| **Section 10** | | |
| 10.1, (8) and the table of totals | `Star.withCube_rect`, `Star.total_arm`, `Star.total_eq` | [StarSpace](Paper11/StarSpace.lean), [StarCharges](Paper11/StarCharges.lean) |
| 10.1, (9), the inherited edges, the exceptional points | `Star.val_arm`, `Star.val_inherited`, `Star.val_al` | [StarBalance](Paper11/StarBalance.lean) |
| **Lemma 15** | `lemma15`, `Star.fillsOn_withCube` | [Statements](Paper11/Statements.lean), [StarSpace](Paper11/StarSpace.lean) |
| 10.1, the space of the arm maps | `Star.Choices`, `Star.choices_space` | [StarEdges](Paper11/StarEdges.lean) |
| 10.2, degrees, colors and cycles | `Star.card_act`, `Star.paint`, `Star.forest_base`, `Star.isOpen_noCyc`, `Star.dense_noCyc` | [StarGraph](Paper11/StarGraph.lean), [StarEdges](Paper11/StarEdges.lean) |
| **Lemma 16** | `Star.lemma16`, `Star.lemma16_connects` | [LemmaSixteen](Paper11/LemmaSixteen.lean), [SliceLinks](Paper11/SliceLinks.lean) |
| **Section 11** | | |
| 11.1, quantiles and their distance | `quant`, `qdist`, `qdist_eq`, `qdist_le`, `qdist_triangle` | [Quantiles](Paper11/Quantiles.lean) |
| **Lemma 17**, mixtures, midpoints | `lemma17`, `qdist_mix_le`, `qdist_mix_mids` | [FlatLaws](Paper11/FlatLaws.lean) |
| **Lemma 18** and the remark after it | `lemma18`, `exists_coupling`, `charge_of_mass_zero` | [LemmaEighteen](Paper11/LemmaEighteen.lean), [Layouts](Paper11/Layouts.lean), [Statements](Paper11/Statements.lean) |
| **Lemma 19**, (10) | `Star.err`, `Star.lemma19` | [ArmErrors](Paper11/ArmErrors.lean), [LemmaNineteen](Paper11/LemmaNineteen.lean) |
| Lemma 19, the three steps, (11) | `Star.lam`, `Star.exists_height`, `Star.lam_target`, `Star.exists_matched` | [SliceHeights](Paper11/SliceHeights.lean), [SpreadHeights](Paper11/SpreadHeights.lean) |
| **Section 12** | | |
| **Proposition 20** | `Star.proposition20` | [PropTwenty](Paper11/PropTwenty.lean) |
| (12), the integral over the parts of L | `Preserved.formula12`, `Star.abs_integral_le`, `Star.loads_on_L` | [Circulation](Paper11/Circulation.lean), [LoadsOnL](Paper11/LoadsOnL.lean), [PropTwenty](Paper11/PropTwenty.lean) |
| why the exceptional set depends on the cover | `exists_outward`, `Star.exceptional_set_depends` | [OutwardChoice](Paper11/OutwardChoice.lean), [CenterRemark](Paper11/CenterRemark.lean) |
| the four arms of the opening example | `Star.four_arms`, `Star.four_arms_choice` | [CenterRemark](Paper11/CenterRemark.lean) |
| **Section 13** | | |
| 13.1, the first charge, the lifted loads | `Star.muV_sides`, `Star.mem_of_clopen`, `Star.lift`, `Star.exact_lift` | [StarBalance](Paper11/StarBalance.lean), [StarLoads](Paper11/StarLoads.lean), [StarSpectra](Paper11/StarSpectra.lean) |
| 13.1, the finite exclusions, the spectra for q > 1 | `Star.mem_of_borel`, `Star.spectra` | [StarSpectra](Paper11/StarSpectra.lean) |
| 13.2, the three pieces | `Frame.fsigma_zone`, `Frame.zoneOf_t`, `Star.zonesV`, `Star.piecewise_lift` | [ThreeZones](Paper11/ThreeZones.lean), [StarLoads](Paper11/StarLoads.lean) |
| 13.2, the combined matching and its regularity | `combine_isPerfect`, `open_inStar`, `Paint.baireSide_of_pieces`, `Paint.bairePerfect_of_pieces` | [PieceMatchings](Paper11/PieceMatchings.lean), [BairePerfect](Paper11/BairePerfect.lean), [Relative](Paper11/Relative.lean) |
| 13.3, every invariant conull set | `restrict`, `borel_restrict_dvd` | [Restrict](Paper11/Restrict.lean), [CorollaryC](Paper11/CorollaryC.lean) |
| 13.3, the common set and its loads | `common_set`, `Frame.negl_bad`, `Frame.plain_sum`, `Star.exists_tail_load`, `corollaryC_core` | [ConullSet](Paper11/ConullSet.lean), [NullPart](Paper11/NullPart.lean), [TailLoads](Paper11/TailLoads.lean), [CorollaryC](Paper11/CorollaryC.lean) |

## Where Lean and the text differ

Both sides use the same constructions, arguments and constants. The differences that remain are bookkeeping.

**Notation and indexing**

- The index n of the cycles and slices starts at 0 instead of 2, and the arms and layers are numbered from 0. The number p = d/q of the text is `n` in the files about the arms.
- The factors of a product stand in the order (D × Q) × P. The construction pools the slices of all cells from the start, as Stage 2 of Section 7.4 does, and `Frame.lemma13` states Lemma 13 for one cell.
- Theorem A speaks of spaces in Lean's lowest universe `Type`. This is no restriction, because every Cantor space is homeomorphic to the space of binary sequences.
- A palette and a finite partition of the layers belong to the data of a frame from the start. In Section 7 there is one layer and one piece.

**Sections 2 to 6**

- The residues modulo d in Lemma 1 are treated as a subgroup of the integers.
- The unmarked trees and the tables come from the trees of Paper 3 with a trivial cyclic mark.
- Lemma 4 is proved for any field of rational or real numbers. Lemma 15 uses it for the field of the masses.
- Cycles are excluded as closed reduced walks. Distinct names count as distinct edges, so parallel edges are excluded too.
- The topology of D is defined by the code of the proof of Lemma 6. `topology_D` shows that it has the neighborhood bases of the text.
- The unmarked tree is drawn star by star. The weight of a star is the sum of the weights of the ordered lists that give it.

**Sections 7 to 13**

- The loads are described by data on the pieces of the space (`Recipe`, `Flow`).
- The integral that defines λ is a finite sum over level sets. The errors in (10) are integrals with values in [0, ∞].
- Formula (12) is stated for every finite system of matchings that preserves a finite measure. Proposition 20 is proved for loads whose sums are k almost everywhere, as Corollary C needs it.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper11
lake env lean --run ../../../tools/check_lean_imports.lean Paper11
lake env lean --run ../../../tools/check_lean.lean Paper11 Paper3 Paper2 BorelDet
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
