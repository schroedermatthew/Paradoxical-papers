# Lean proofs for *Measurable Perfect Matchings in Expanding Graphs*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

- [Defs.lean](Paper10/Defs.lean) contains the definitions of Section 1.1: the graphs (`IsGivenBy`), the edge measure (`cut`), expansion (1) (`Expands`), the number of odd components (`omega`) and the conditions (2) (`StrictTutte`) and (3) (`TutteGap`).
- [TheoremAa.lean](Paper10/TheoremAa.lean) and [TheoremAb.lean](Paper10/TheoremAb.lean) state the two parts of Theorem A at the end.
- [Examples.lean](Paper10/Examples.lean) shows that the hypotheses of the main results can be satisfied.
- [Audit.lean](Paper10/Audit.lean) lists the axioms behind each main statement. The [degree-zero test](Paper10/ZeroDegree.lean) checks why the regular corollary in §9 needs positive degree.

A matching is given by its partner map `m`, an involution of the vertices that moves only the ends of the edges of the matching. The points without a partner are the fixed points of `m`. In the proofs, `R.IsGraph G` says that `G` is a locally finite Borel graph inside a relation `R` that is given by countably many measure-preserving Borel maps between Borel sets.

## Paper and Lean

| Paper 10 | Lean | File |
|---|---|---|
| **Section 1** | | |
| 1.1, graphs, edge measure, expansion (1) | `IsGivenBy`, `cut`, `Expands` | [Defs](Paper10/Defs.lean) |
| 1.1, representatives of a family and the number of its members | `MPRel.IsFam.exists_transversal`, `count`, `MPRel.IsFam.count_eq_measure` | [Atomless](Paper10/Atomless.lean), [Transport](Paper10/Transport.lean) |
| 1.1, odd components, conditions (2) and (3) | `oddComps`, `omega`, `StrictTutte`, `TutteGap` | [Components](Paper10/Components.lean), [Defs](Paper10/Defs.lean) |
| 1.1, ω(A) ≤ μ(A) if a matching covers almost every vertex | `omega_le_of_matching_completed`, `omega_le_of_matching` | [CompletedRemarks](Paper10/CompletedRemarks.lean), [Remarks](Paper10/Remarks.lean) |
| 1.1, measurable sets in place of Borel sets, saturation of a null set | `expands_iff`, `strictTutte_iff`, `tutteGap_iff`, `exists_borel_matching`, `MPRel.exists_null` | [Completion](Paper10/Completion.lean), [NullSets](Paper10/NullSets.lean) |
| **Theorem A(a)** | `theoremA_a` | [TheoremAa](Paper10/TheoremAa.lean) |
| **Theorem A(b)** | `theoremA_b` | [TheoremAb](Paper10/TheoremAb.lean) |
| 1.2, independent sets | `measure_independent_le_completed`, `measure_independent_le` | [CompletedRemarks](Paper10/CompletedRemarks.lean), [Rotation](Paper10/Rotation.lean) |
| 1.3, neighbors in a regular forest | `forest_neighbors` | [Remarks](Paper10/Remarks.lean) |
| **Section 2** | | |
| **Lemma 1** | `lemma1`, `MPRel.lemma1` | [Defs](Paper10/Defs.lean), [Relation](Paper10/Relation.lean) |
| the edge measure is symmetric, the integral for the number of members | `cut_symm`, `MPRel.IsFam.count_eq` | [Cuts](Paper10/Cuts.lean), [Transport](Paper10/Transport.lean) |
| alternating and augmenting paths | `Alt`, `IsAugmenting` | [Paths](Paper10/Paths.lean) |
| **Lemma 2** (for every finite measure) | `lemma2` | [LemmaTwo](Paper10/LemmaTwo.lean) |
| Lemma 2, sets of disjoint paths, exchange of edges, mass of the used paths | `Turn`, `exists_turn`, `swap`, `measure_onUsed_le` | [Turns](Paper10/Turns.lean), [Swap](Paper10/Swap.lean) |
| **Section 3** | | |
| **Proposition 3** | `proposition3_completed`, `proposition3` | [CompletedMatching](Paper10/CompletedMatching.lean), [PropThree](Paper10/PropThree.lean) |
| markers, blocks and the set I_N | `exists_marker`, `IsMarker.measure_blocks`, `IsMarker.measure_keep` | [Markers](Paper10/Markers.lean) |
| the edges that cross a point | `crossing_succ`, `no_matching` | [Parity](Paper10/Parity.lean) |
| irrational rotations, triangles | `rotation_example`, `powerGraph_triangle` | [Rotation](Paper10/Rotation.lean), [Remarks](Paper10/Remarks.lean) |
| **Section 4** | | |
| **Lemma 4** | `lemma4_paths`, `lemma4` | [Paths](Paper10/Paths.lean) |
| (4), (5), (6) | `eLen_partner`, `card_tail`, `tail_adj` | [Search](Paper10/Search.lean) |
| **Lemma 5** | `lemma5` | [FamilyEdges](Paper10/FamilyEdges.lean), [Families](Paper10/Families.lean) |
| the example after Lemma 5 | `family_grows` | [Remarks](Paper10/Remarks.lean) |
| **Section 5** | | |
| infinite components, no atoms | `exists_subset_measureReal_eq`, `ae_infinite`, `measure_singleton_eq_zero` | [Atomless](Paper10/Atomless.lean) |
| (8), (9) | `disjoint_od_iff`, `Stage.measure_tail` | [PropEight](Paper10/PropEight.lean), [StageMeasure](Paper10/StageMeasure.lean) |
| clusters | `cluster`, `exists_least` | [Clusters](Paper10/Clusters.lean) |
| (10), (11), (12), (15) | `Stage.long_path`, `Stage.clus_eq`, `Stage.ev_clus`, `Stage.no_edge`, `Stage.adj_even_place` | [Stage](Paper10/Stage.lean) |
| (13), (14) | `Stage.measure_allT`, `Stage.tail_le` | [StageMeasure](Paper10/StageMeasure.lean) |
| **Section 6** | | |
| **Lemma 6**, (16) | `Stage.lemma6` | [LemmaSix](Paper10/LemmaSix.lean), [Isolate](Paper10/Isolate.lean) |
| (17) and the estimate after it | `fstar`, `avg`, `setLIntegral_le` | [Rearrange](Paper10/Rearrange.lean) |
| **Proposition 7**, (18) | `proposition7_completed`, `proposition7` | [CompletedMatching](Paper10/CompletedMatching.lean), [PropSeven](Paper10/PropSeven.lean) |
| (19) and the count of the indices | `Stage.clusters_le`, `count_group` | [Growth](Paper10/Growth.lean), [Counting](Paper10/Counting.lean) |
| **Section 7** | | |
| **Proposition 8**, (20) | `proposition8_completed`, `proposition8`, `pathBound` | [CompletedMatching](Paper10/CompletedMatching.lean), [PropSeven](Paper10/PropSeven.lean), [PropEight](Paper10/PropEight.lean), [Steps](Paper10/Steps.lean) |
| bounded degree, O(log²(2/u)) | `short_path_log_completed`, `pathBound_le`, `short_path_log` | [CompletedMatching](Paper10/CompletedMatching.lean), [PropSeven](Paper10/PropSeven.lean) |
| (21) and the sum of the bounds | `formula21`, `sum_pathBound_ne_top` | [Moment](Paper10/Moment.lean), [TheoremAa](Paper10/TheoremAa.lean) |
| the single upper bound for each D_j is not enough | `avgE_le_crude`, `sum_crude` | [MomentConverse](Paper10/MomentConverse.lean) |
| **Section 8** | | |
| **Lemma 9**, (22), (23) | `lemma9_a_completed`, `lemma9_b_completed`, `lemma9_a`, `lemma9_b`, `formula23` | [CompletedHall](Paper10/CompletedHall.lean), [LemmaNine](Paper10/LemmaNine.lean), [TwoSides](Paper10/TwoSides.lean) |
| (24), matchings of K − {v} | `Critical`, `Critical.exists_matching` | [Factor](Paper10/Factor.lean) |
| **Proposition 10** | `proposition10` | [PropTen](Paper10/PropTen.lean) |
| the size of the sets, (25) | `exists_size`, `formula25` | [Sizes](Paper10/Sizes.lean), [FormulaTwentyFive](Paper10/FormulaTwentyFive.lean) |
| (26), (27) | `exists_matching_miss`, `formula27` | [Miss](Paper10/Miss.lean), [Compare](Paper10/Compare.lean) |
| the limit set | `exists_fast`, `tendsto_members` | [Subsequence](Paper10/Subsequence.lean), [LimitSet](Paper10/LimitSet.lean) |
| **Section 9** | | |
| a spectral gap gives expansion, matchings under (2) | `lap_inner`, `expands_of_gap`, `gap_matching` | [Laplacian](Paper10/Laplacian.lean) |
| [HST26, Theorem 7.8] without atoms, the triangle | `strictTutte_of_ratio`, `triangle_example` | [RatioTutte](Paper10/RatioTutte.lean), [SpectralRemarks](Paper10/SpectralRemarks.lean) |
| comparison in bounded degree | `tutteGap_of_strictTutte` | [Regular](Paper10/Regular.lean) |
| regular graphs, two measurable sides | `two_sides_completed`, `not_strictTutte_of_two_sides_completed`, `tutteGap_of_regular`, `regular_matching`, `not_strictTutte_of_two_sides` | [CompletedSides](Paper10/CompletedSides.lean), [Regular](Paper10/Regular.lean) |
| graphs without odd cycles | `le_edgesOut_of_no_odd_cycle`, `bipartite_matching` | [OddCycles](Paper10/OddCycles.lean) |
| infinite transitive components | `le_edgesOut_of_transitive`, `transitive_matching` | [Transitive](Paper10/Transitive.lean) |
| graphs of free actions, their components | `actionGraph`, `cayleyIso`, `action_matching` | [Cayley](Paper10/Cayley.lean) |
| the shift on [0, 1]^Γ, its free part, its spectral gap | `product_free`, `bernoulli_gap` | [Bernoulli](Paper10/Bernoulli.lean) |
| Kesten's theorem | `Amenable`, `kesten`, `kesten_action` | [Amenable](Paper10/Amenable.lean), [Kesten](Paper10/Kesten.lean) |
| Cayley graphs, factors of independent random variables | `cayley_matching`, `factor_matching` | [FactorMatching](Paper10/FactorMatching.lean) |
| **Proposition 11**, (28) | `proposition11`, `spectralBound`, `spectralBound_values`, `spectralBound_lt_first` | [PropEleven](Paper10/PropEleven.lean) |
| Proposition 11, degree three | `proposition11_three`, `lowest_le_of_five`, `exists_five` | [PropEleven](Paper10/PropEleven.lean), [DegreeThree](Paper10/DegreeThree.lean), [FiveVertices](Paper10/FiveVertices.lean) |
| distance layers and test functions | `cut_sUnion_eq`, `MPRel.IsFam.exists_small`, `measure_layer_le`, `integral_decay_le`, `gap_le_of_test` | [SmallUnions](Paper10/SmallUnions.lean), [Layers](Paper10/Layers.lean), [Decay](Paper10/Decay.lean), [TestSets](Paper10/TestSets.lean) |
| first-layer test and centering | `firstLayerTest`, `lap_firstLayer_le_zero`, `integral_firstLayer_le`, `firstLayer_centered_le`, `lowest_le_firstLayer` | [FirstLayer](Paper10/FirstLayer.lean) |
| why t = 0.5468 | `lamOf_strictMono`, `vOf_div_wOf`, `factors_strictAnti`, `choice_of_t` | [SpectralRemarks](Paper10/SpectralRemarks.lean) |
| the remark on m₁ ≤ 2 m₀ | `ratio_matching` | [SpectralRemarks](Paper10/SpectralRemarks.lean) |
| **Section 10** | | |
| 10.1, only the case (2) is open, the limit of the summation | `strict_or_matching`, `cube_le_sum`, `sum_cost_iff` | [TheoremAb](Paper10/TheoremAb.lean), [MomentConverse](Paper10/MomentConverse.lean) |
| 10.2, the relation of Proposition 3 is hyperfinite | `powerGraph_reachable`, `powerGraph_hyperfinite` | [Powers](Paper10/Powers.lean), [Hyperfinite](Paper10/Hyperfinite.lean) |
| §10.3, edge function from a Borel matching | `edge_witness` uses §1.1 for the initial reduction to a Borel partner map. With ordered edges the squared norm doubles. Nonvanishing and the zero-sum identity are unchanged. | [MatchingRemarks](Paper10/MatchingRemarks.lean) |
| §10.4, retaining prescribed ports | `selected_extension` for any symmetric selection of one or three incident edges, with exactly the selected external edges. Pairings are fixed by the unused subset of positions. | [MatchingRemarks](Paper10/MatchingRemarks.lean) |
| 10.3, B, B*, Q, the zero sum that a matching would give | `sumAt`, `endSum`, `signless`, `adjoint`, `sumAt_endSum`, `signless_eq`, `sumAt_matching` | [Signless](Paper10/Signless.lean) |
| **Proposition 12** | `proposition12` | [PropTwelve](Paper10/PropTwelve.lean) |
| Proposition 12, the estimate and the selected edges | `volume_contributes`, `signless_bound`, `exists_sparse`, `selected_ne_endSum` | [Coarea](Paper10/Coarea.lean), [SignlessBound](Paper10/SignlessBound.lean), [SparseEdges](Paper10/SparseEdges.lean), [SelectedEdges](Paper10/SelectedEdges.lean) |
| **Proposition 13** | `proposition13` | [CliqueEquality](Paper10/CliqueEquality.lean) |
| Proposition 13, the new graph, one or three external edges | `replace`, `isGraph_replace`, `external_edges` | [Fiber](Paper10/Fiber.lean), [Remarks](Paper10/Remarks.lean) |
| Proposition 13, parents and the parity rule | `exists_net`, `exists_one_ended`, `exists_selection`, `clique_matching` | [Toward](Paper10/Toward.lean), [OneEnded](Paper10/OneEnded.lean), [ParityRule](Paper10/ParityRule.lean), [CliqueMatching](Paper10/CliqueMatching.lean) |
| Proposition 13, the constant 1/2 | `clique_strictTutte`, `clique_exact_counts`, `half_le_of_clique` | [CliqueTutte](Paper10/CliqueTutte.lean), [CliqueEquality](Paper10/CliqueEquality.lean) |
| **Proposition 14** | `proposition14_completed`, `proposition14` | [CompletedSides](Paper10/CompletedSides.lean), [PropFourteen](Paper10/PropFourteen.lean) |
| Proposition 14, exchange on a permutation cycle, Tutte–Berge, the two deletions | `exchange`, `tutte_berge`, `exists_deletions` | [Exchange](Paper10/Exchange.lean), [TutteBerge](Paper10/TutteBerge.lean), [PortSets](Paper10/PortSets.lean) |

## Examples

The hypotheses of the main results can be satisfied. The examples are in [Examples.lean](Paper10/Examples.lean).

- The free group with two generators acts on the character lattice by the matrices with rows (1, 2), (0, 1) and (1, 0), (2, 1). The torus action uses their inverse transposes. On the free part this gives a four-regular forest whose Laplacian has the gap 1/2 ([Torus](Paper10/Torus.lean), [TorusGap](Paper10/TorusGap.lean), [FreeForest](Paper10/FreeForest.lean), [FreePart](Paper10/FreePart.lean)). It satisfies the hypotheses of Proposition 11 (`example_propositionEleven`) and of Proposition 13 (`example_propositionThirteen`).
- Replace its vertices by cliques. The new graph satisfies (1), (2) with c = 1/2 and the moment condition, that is, the hypotheses of Theorem A(a) (`example_theoremA`, [CliqueExpansion](Paper10/CliqueExpansion.lean)).
- The free group also acts on two copies of the torus, and every generator exchanges the copies. The graph satisfies (1) and (3), but (2) fails for every c < 1. These are the hypotheses of Proposition 10 (`example_propositionTen`, [TwoCopies](Paper10/TwoCopies.lean)).
- Irrational rotations give examples for Propositions 3 and 12 (`rotation_example`, `example_propositionTwelve`). Proposition 14 uses the rotation **together with the exchange of two copies** and a three-vertex path with its two endpoints as ports (`example_propositionFourteen`). The exchange gives the required two measurable sides.
- The free group with two generators is not amenable (`freeGroup_not_amenable`).
- On a one-point probability space the empty graph is 0-regular, satisfies (1) and the degree-zero cut condition, and has no covering matching. See `ZeroDegree.expansion`, `ZeroDegree.outgoing`, `ZeroDegree.noCover` and `ZeroDegree.noGap` in [ZeroDegree](Paper10/ZeroDegree.lean).

## Where Lean and the text differ

The argument comparison covers §§1–10. The following conventions explain how to read the paired proofs.

- **Measurability.** In the standard Borel presentation, `MeasurableSet` and `Measurable` mean Borel. [Completion](Paper10/Completion.lean) transfers the numerical tests (1)–(3). For the full statements use the names ending in `_completed` above. They accept `NullMeasurableSet` or `NullMeasurable` for input sets and maps. Borel matchings in the conclusions suffice in the completion.
- **Null sets.** Isolating the exceptional vertices preserves search and path data elsewhere. In Proposition 14 the base stays regular. All vertices in exceptional fibers are included in the deletion. No Borel coloring of those fibers is required.
- **Choices.** A choice in a finite set uses a Borel injection into ℝ as the Borel order. A choice of a map on every member of a family takes the first one in a countable list of Borel functions (`exists_choice`).
- **Lemma 2.** A separate length and a separating box index each class of paths. The recurrent sequence of turns uses paired natural numbers.
- **Section 4.** The definitions are stated for a set K with any number of unmatched points. This covers the search from U in Section 5 and the search with one root.
- **Proposition 3.** An edge that crosses a point is counted at its lower end.
- **Lemma 9.** The directed search is represented by alternating paths of length at most `2k` ending on the first side.
- **Proposition 10.** Lean starts the sequence at zero, so the error at step `i` is `1/(i+1)`. The text starts at one. The limit is represented by the Borel liminf.
- **Section 9.** Lean writes the Laplacian form as an integral over directed edges. The cited spectral and finite-cut inputs have separate proofs, including the argument using characters of the product of circles for the Bernoulli shift.
- **Proposition 12.** The tests use signs and squared levels. Squared norms on ordered edges are twice the squared norms in the paper. The proper-range witness is symmetric.
- **Proposition 13.** The proof works for any Borel labeling. The ordering used in the text exists by `exists_labeling`. The integer rank, parity on the invariant conull part, port pairing and both equality masses are proved explicitly.
- **Proposition 14.** The partner maps are permutations. Each fixes the vertices left uncovered by that matching. The exchange uses a whole cycle of their product.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper10
lake env lean --run ../../../tools/check_lean_imports.lean Paper10
lake env lean --run ../../../tools/check_lean.lean Paper10
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
