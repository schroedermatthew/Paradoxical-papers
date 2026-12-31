# Lean proofs for *Clopen and Borel Perfect Matchings with Prescribed Coverage*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

- [Paper.lean](Paper1/Paper.lean) states Theorems O and A in the paper's terms.
- [TheoremCa.lean](Paper1/TheoremCa.lean), [TheoremCb.lean](Paper1/TheoremCb.lean), [TheoremC.lean](Paper1/TheoremC.lean) and [TheoremCd.lean](Paper1/TheoremCd.lean) do the same for parts (a), (b), (c) and (d) of Theorem C.
- [TheoremB.lean](Paper1/TheoremB.lean) states Theorem B in the paper's terms, at the end of the file. [DirectProof.lean](Paper1/DirectProof.lean) proves it a second time, as at the end of Section 7.4, and [Removal.lean](Paper1/Removal.lean) contains the lemma from [KL23] that this proof uses.
- [Lemma41.lean](Paper1/Lemma41.lean) states Lemma 4.1 as in the text. [PaperConstants.lean](Paper1/PaperConstants.lean) proves it for signed labels, with the same constants. [PaperDistances.lean](Paper1/PaperDistances.lean) states Theorem C(d) with the distances from the recursion in Section 6.2.
- [Section1.lean](Paper1/Section1.lean) contains the remarks of Section 1, with the test in Figure 1 and the example of a walk that returns only at the limit. [WorkedExamples.lean](Paper1/WorkedExamples.lean) tests Definition 1.1 at two consecutive cutoffs and checks the examples in Sections 8.1 and 8.5.
- [Statements.lean](Paper1/Statements.lean) states Corollary 2.1 and Lemmas 3.1, 3.2 and 3.3 as they are printed. The construction in the proof of Lemma 3.2(b) is in [Basic.lean](Paper1/Basic.lean), and the one of the ears in [Lemma33.lean](Paper1/Lemma33.lean).
- [Corollary21.lean](Paper1/Corollary21.lean) contains Corollary 2.1 in the setup of Theorem A. [Consequences.lean](Paper1/Consequences.lean) and [BaireParadox.lean](Paper1/BaireParadox.lean) state the two consequences in Section 7.5.
- [OneSpace.lean](Paper1/OneSpace.lean) states Proposition 6.2, at the end of the file. [Example65.lean](Paper1/Example65.lean) contains the graph with three sheets, [Example66.lean](Paper1/Example66.lean) the first two parts of Section 6.6 and [FixedDistance.lean](Paper1/FixedDistance.lean) the last part. [Boundary.lean](Paper1/Boundary.lean) defines the boundary of the free group, [WordFamily.lean](Paper1/WordFamily.lean) constructs the words `w(α)`, [ClopenCover.lean](Paper1/ClopenCover.lean) the space `Y`, and [ThreeSheets.lean](Paper1/ThreeSheets.lean) the graph. [Returns.lean](Paper1/Returns.lean) contains the remarks at the end of Section 6.4.
- [Tarski.lean](Paper1/Tarski.lean) states Theorem 8.1 and Corollary 8.2. [Means.lean](Paper1/Means.lean) states Corollary 8.3, [Equidecomposition.lean](Paper1/Equidecomposition.lean) Corollary 8.4, and [Schreier.lean](Paper1/Schreier.lean) Corollary 8.5. [NoSides.lean](Paper1/NoSides.lean) contains the example at the end of Section 8.5.
- [Theorem91.lean](Paper1/Theorem91.lean) states Theorem 9.1 for all actions and for minimal actions, at the end of the file. [Measured.lean](Paper1/Measured.lean) contains the variant with an invariant probability. [Actions.lean](Paper1/Actions.lean) defines the spaces of actions. [Examples91.lean](Paper1/Examples91.lean) writes the theorem out for the system in the text of Section 9.1, and applies it to actions of the integers.
- [Corollary92.lean](Paper1/Corollary92.lean) states Corollary 9.2. Its three equivalences are the fields of the structure `OrdinaryTestsSuffice`. [Corollary93.lean](Paper1/Corollary93.lean) states Corollary 9.3, for a list of allowed pairs and for the numbers of pieces. [FreePieces.lean](Paper1/FreePieces.lean) contains the example with `2m` pieces. [Examples92.lean](Paper1/Examples92.lean) applies both corollaries.
- [Proposition94.lean](Paper1/Proposition94.lean) states Proposition 9.4 in its three cases, and the remark at the end of Section 9.4. [Tuples.lean](Paper1/Tuples.lean) defines the space of tuples. [Examples94.lean](Paper1/Examples94.lean) contains an example with infinite lines. [ForestExample.lean](Paper1/ForestExample.lean) gives a four-label forest with no invariant probability. [Coverage.lean](Paper1/Coverage.lean) proves the equivalence of relative and ambient coverage for clopen requests and the two claims about the dense invariant set in Section 9.5.
- [Theorem95.lean](Paper1/Theorem95.lean) states Theorem 9.5. Its three parts are the fields of the structure `IsFineExtension`. [Descent.lean](Paper1/Descent.lean) covers Section 9.6, with the example of the 3-adic integers. [Examples9.lean](Paper1/Examples9.lean) applies Theorem 9.5.
- [Audit.lean](Paper1/Audit.lean) proves that the working definitions agree with Definition 1.1 and with the usual graph distance. It states Theorem B once more with Mathlib's own perfect matchings. It also applies each theorem to an example, so the hypotheses can be satisfied. The examples for Theorems B, C(b), C(c) and C(d) are uncountable spaces, which Theorem O does not cover.

| In the paper | In Lean | File |
| --- | --- | --- |
| Definition 1.1 | `T`, with `T_one_iff` for the case `t = 1` | [Split](Paper1/Split.lean), [Audit](Paper1/Audit.lean) |
| Definition 1.1, boundary check on one edge | `CutoffExample.small_exempt`, `CutoffExample.at_boundary` | [WorkedExamples](Paper1/WorkedExamples.lean) |
| Figure 1 | `figure1_components`, `figure1` | [Section1](Paper1/Section1.lean) |
| Section 1.1, splitting a test | `margin_of_connected` | [Split](Paper1/Split.lean) |
| Section 1.1, the displayed form with all finite odd components | `IsAllOdd`, `T_one_iff_allOdd` | [Section1](Paper1/Section1.lean) |
| Section 1.1, the remark on larger cutoffs | `T_iff_allOdd` | [Section1](Paper1/Section1.lean) |
| Definition 1.1 for an induced graph `G ↾ W` | `T_induce_iff` | [Lemma41](Paper1/Lemma41.lean) |
| Section 1.2, Theorem B under the strict Hall inequality | `theoremB_hall` | [Consequences](Paper1/Consequences.lean) |
| Section 1.2, neighbors in an acyclic regular graph | `le_ncard_neighbors_of_isAcyclic` | [Forests](Paper1/Forests.lean) |
| Condition (LS) | `LS` | [Paper](Paper1/Paper.lean) |
| Section 1.3, words | `wordMap`, `isClopen_wordMap` | [Section1](Paper1/Section1.lean) |
| Section 1.3, a walk that returns only at the limit | `continuous_exchange`, `walk_example` | [Section1](Paper1/Section1.lean) |
| Clopen matching on `U` | `ClopenMatchingOn` | [TheoremC](Paper1/TheoremC.lean) |
| Section 1.3, signed choices and the partner map | `IsSignedChoice`, `ClopenMatchingOn.exists_choice`, `IsSignedChoice.clopenMatchingOn`, `IsSignedChoice.exists_involution` | [Section1](Paper1/Section1.lean) |
| Section 1.3, the sides are clopen | `isClopen_side` | [Corollary21](Paper1/Corollary21.lean) |
| Section 1.4 | `exists_choice_of_finite`, `exists_injective_of_hall`, `exists_matching_of_hall`, `exists_matching_of_hall_both` | [Choices](Paper1/Choices.lean), [Ordinary](Paper1/Ordinary.lean) |
| Theorem O | `theoremO`, `theoremO_definition11` | [Paper](Paper1/Paper.lean), [Audit](Paper1/Audit.lean) |
| Theorem A | `theoremA` | [Paper](Paper1/Paper.lean) |
| Theorem B | `Printed.theoremB`, `theoremB`, `theoremB_mathlib` | [Printed](Paper1/Printed.lean), [TheoremB](Paper1/TheoremB.lean), [Audit](Paper1/Audit.lean) |
| Theorem C(a) | `Printed.theoremC_a`, `Printed.theoremC_a_finite`, `Printed.theoremC_a_compact`, `theoremC_a`, `theoremC_a_finite`, `theoremC_a_compact` | [Printed](Paper1/Printed.lean), [TheoremCa](Paper1/TheoremCa.lean) |
| Theorem C(b) | `theoremC_b`, `theoremC_b_everywhere` | [TheoremCb](Paper1/TheoremCb.lean) |
| Theorem C(c) | `theoremC_c`, `theoremC_c_everywhere` | [TheoremC](Paper1/TheoremC.lean) |
| Theorem C(d), with the formulas for the distances in Section 6.2 | `theoremC_d_bipartite`, `theoremC_d_bounded`, `everywhere_of_cover` | [TheoremCd](Paper1/TheoremCd.lean) |
| Theorem C(d), with the recursion in Section 6.2 | `theoremC_d_bipartite_text`, `theoremC_d_bounded_text` | [PaperDistances](Paper1/PaperDistances.lean) |
| Section 2.1, partitions and finite tests | `IsCellPartition`, `testGraph`, `PassesTest` | [TheoremCa](Paper1/TheoremCa.lean) |
| Section 2.1, numerical version | `card_selections_eq_coeff`, `passesTest_iff_coeff_pos` | [TestPolynomial](Paper1/TestPolynomial.lean) |
| Figure 2, and the polynomial of the refined example | `figure2`, `figure2_polynomial` | [TestPolynomial](Paper1/TestPolynomial.lean) |
| Section 2.3 | `exists_choice_of_finite`, `exists_consistent_of_tests`, `exists_matching_of_consistent` | [Choices](Paper1/Choices.lean), [TheoremCa](Paper1/TheoremCa.lean) |
| Section 2.4, clopen base | `exists_clopen_base` | [TheoremO](Paper1/TheoremO.lean) |
| Section 2.4, Theorem O from C(b) | `theoremO_of_theoremC_b` | [TheoremCb](Paper1/TheoremCb.lean) |
| Corollary 2.1 | `corollary21`, proved as `exists_cover_of_side` | [Statements](Paper1/Statements.lean), [Presentations](Paper1/Presentations.lean) |
| Corollary 2.1 in the setup of Theorem A | `corollary21_oriented` | [Corollary21](Paper1/Corollary21.lean) |
| Corollary 2.1, the attached trees and the count | `attach`, `hallOn_attach` | [Trees](Paper1/Trees.lean) |
| Lemma 3.1 | `lemma31`, proved as `tutteMargin_of_hallMargin` and `hallMargin_of_tutteMargin` | [Statements](Paper1/Statements.lean), [Paper](Paper1/Paper.lean) |
| Lemma 3.1 on a remaining set, for arbitrary finite sets | `tutteMargin_of_hallOn`, `hallOn_of_tutteMargin` | [Hall](Paper1/Hall.lean) |
| Lemma 3.2 | `lemma32`, proved as `exists_rays_and_bounded_pairs` | [Statements](Paper1/Statements.lean) |
| Lemma 3.2(a) | `exists_ray`, `exists_rays` | [Basic](Paper1/Basic.lean), [Local](Paper1/Local.lean) |
| Lemma 3.2(b), one enlargement, the stages and the final set | `IsEnlargement`, `IsStage`, `exists_final_stage` | [Basic](Paper1/Basic.lean) |
| Lemma 3.2(b), the size and the margin | `IsStage.card_le`, `IsStage.margin`, `exists_bounded_pairs` | [Basic](Paper1/Basic.lean) |
| Lemma 3.3 | `IsEarDecomposition`, `lemma33`, proved as `exists_earDecomposition` | [Statements](Paper1/Statements.lean), [Lemma33](Paper1/Lemma33.lean) |
| Section 3.3, the rays that leave the pattern, with the rule of Section 4.2 | `escape` | [Escape](Paper1/Escape.lean) |
| Section 4.1, Lemma 3.2(b) for the component of `x` | `componentOf`, `exists_pattern` | [Local](Paper1/Local.lean) |
| Section 4.1, room for further steps | `Lift`, `exists_lift` | [Ears](Paper1/Ears.lean), [Labels](Paper1/Labels.lean) |
| Section 4.1, the list of defined words | `wordsAt`, `wordsAt_locally_constant` | [Section1](Paper1/Section1.lean) |
| Section 4.1, finite word test | `word_test` | [Cells](Paper1/Cells.lean) |
| Section 4.1, balls around closed and clopen sets | `isClosed_ball`, `isClopen_ball` | [Cells](Paper1/Cells.lean) |
| Section 4.1, the relation `d_H(u, v) ≤ s` is closed | `isClosed_ball_rel` | [Compact](Paper1/Compact.lean) |
| Section 4.2, the rule, and the sets over one ear | `Settled`, `ear_removal` | [Escape](Paper1/Escape.lean), [Ears](Paper1/Ears.lean) |
| Section 4.2, the set `Z(P)` | `exists_removal_of_pattern`, `exists_removal` | [Local](Paper1/Local.lean) |
| Section 4.3 | `Removed.survive`, `Lift.path_inj` | [Count](Paper1/Count.lean) |
| Section 4.4 | `Removed.many_hits` | [Count](Paper1/Count.lean) |
| Section 4.5 | `Removed.inner_count`, `margin_after_removal_explicit` | [Margin](Paper1/Margin.lean) |
| Section 4.6, near `Z` | `Removed.near_side`, `Removed.near_hall` | [Bipartite](Paper1/Bipartite.lean) |
| Section 4.6, arbitrary distance | `Removed.hall_after` | [Bipartite](Paper1/Bipartite.lean) |
| Lemma 4.1 | `Printed.lemma41`, `LocalRemoval`, `lemma41_statement` | [Printed](Paper1/Printed.lean), [Lemma41](Paper1/Lemma41.lean) |
| Lemma 4.1 for signed labels | `lemma41`, `lemma41_bounded`, `lemma41_bipartite` | [PaperConstants](Paper1/PaperConstants.lean) |
| Section 4.5, the margin `min {e/2, γ/(2c)}` | `textMargin`, `lemma41_general` | [Uniform](Paper1/Uniform.lean), [PaperConstants](Paper1/PaperConstants.lean) |
| Section 4.5, upper bounds in place of `D` and `\|B₁\|` | `textMargin_anti`, `closed_le_textMargin` | [Uniform](Paper1/Uniform.lean) |
| Lemma 5.1 | `lemma51`, proved as `separated_removals` | [Audit](Paper1/Audit.lean), [Separated](Paper1/Separated.lean) |
| Section 5.1, components of either parity | `exists_leaf`, `TutteMargin.either_parity` | [Separated](Paper1/Separated.lean) |
| Section 5.2 | `exists_clopen_separated`, `compact_step` | [Compact](Paper1/Compact.lean) |
| Section 5.3, the requests | `exists_open_of_requests`, `ideal_step` | [TheoremCb](Paper1/TheoremCb.lean) |
| Section 5.3, the limit | `exists_limit` | [Limit](Paper1/Limit.lean) |
| Section 5.3, separable spaces | `theoremC_b_dense`, `theoremC_b_baire` | [TheoremCb](Paper1/TheoremCb.lean) |
| Section 5.3, extremally disconnected spaces | `theoremC_b_extremallyDisconnected` | [TheoremCb](Paper1/TheoremCb.lean) |
| Lemma 6.1 | `lemma61`, proved in `exists_separated` | [Cells](Paper1/Cells.lean) |
| Section 6.2 | `closed_step`, `separated_sets_labels` | [Recursion](Paper1/Recursion.lean) |
| Sections 6.2 and 6.3, the union of the removed sets is clopen | `isClopen_iUnion_of_locallyFinite` | [Cells](Paper1/Cells.lean) |
| Section 6.2, the recursion for the distances | `stepMargin`, `stepDist`, `separated_sets_text` | [PaperDistances](Paper1/PaperDistances.lean) |
| Section 6.2, from the recursion to the formulas | `stepMargin_growth`, `bipartiteTextDist_le`, `boundedTextDist_le` | [TheoremCd](Paper1/TheoremCd.lean) |
| Section 6.3 | `cutoff_step` | [Cutoff](Paper1/Cutoff.lean) |
| Section 6.3, `t ≥ 2` | `two_le_cutoff` | [TheoremC](Paper1/TheoremC.lean) |
| Section 6.4 | `small_test`, `large_test`, `cutoff_after_pairs` | [Pairs](Paper1/Pairs.lean) |
| Section 6.4, clopen sets `K_j` | `return_bound_of_clopen`, `theoremC_c_clopen` | [TheoremC](Paper1/TheoremC.lean) |
| Section 6.4, words that fix a neighborhood, and group moves | `return_bound_of_fixing`, `return_bound_of_stabilizer` | [Returns](Paper1/Returns.lean) |
| Section 6.4, the choice `t_j = C j²` | `quadratic_cutoffs`, `theoremC_c_quadratic` | [Returns](Paper1/Returns.lean) |
| Section 6.5, the boundary of the free group, and cancellation | `Boundary`, `cancellation`, `dense_orbit` | [Boundary](Paper1/Boundary.lean) |
| Proposition 6.2 | `MatchesAllGraphs`, `proposition62` | [OneSpace](Paper1/OneSpace.lean) |
| Section 6.5, the graph with three sheets, and the maps `φ_a` and `φ_b` | `sheetGraph`, `firstMove_bijective`, `card_moves_of_free`, `hallOn_sheetGraph` | [ThreeSheets](Paper1/ThreeSheets.lean) |
| Section 6.5, the margins and the explicit matching for three sheets | `hallOn_boundary`, `T_boundary`, `example65_first_letter` | [Example65](Paper1/Example65.lean) |
| Section 6.5, the compact family of words | `WordFamily`, `exists_wordFamily` | [WordFamily](Paper1/WordFamily.lean) |
| Section 6.5, cancellation and separation of the words | `no_shift`, `eq_one_of_smul_eq`, `orbit_iff`, `two_mul_le_norm` | [WordFamily](Paper1/WordFamily.lean) |
| Section 6.5, the clopen sets `U_j` and the space `Y` | `exists_clopenCover`, `space`, `IsCodedSpace` | [ClopenCover](Paper1/ClopenCover.lean) |
| Section 6.5, the sets `K_j` and their separation | `placed`, `placed_separated` | [ClopenCover](Paper1/ClopenCover.lean) |
| Section 6.5, a clopen cover of the three sheets at the prescribed distances | `IsExample65`, `example65` | [Example65](Paper1/Example65.lean) |
| Section 6.6, a cover by partial transversals | `reachable_smul`, `fairCoins`, `flipBit`, `exists_notMem_of_tail`, `not_covered` | [Example66](Paper1/Example66.lean) |
| Section 6.6, equivariant maps to Hausdorff spaces | `WordFamily.exists_pair`, `constant_of_eq`, `constant_or_injOn`, `constant_of_countable`, `ClopenCover.no_countable_reduction` | [Example66](Paper1/Example66.lean) |
| Sections 6.5 and 6.6, for one and the same space | `IsExample66`, `exists_one_space` | [Example66](Paper1/Example66.lean), [OneSpace](Paper1/OneSpace.lean) |
| Section 6.6, a free Cantor action with an invariant probability | `ballHom`, `PermGroup`, `exists_invariant` | [FixedDistance](Paper1/FixedDistance.lean) |
| Section 6.6, why a fixed distance would fail | `exists_finite_cover`, `not_matching_of_invariant`, `fixed_distance_fails` | [FixedDistance](Paper1/FixedDistance.lean) |
| Section 7.1, the new topology | `exists_topology` | [Borel](Paper1/Borel.lean) |
| Section 7.1, the labels `h_i`, condition (LS), and all of it together | `IsPresentation.label`, `IsPresentation.ls_label`, `exists_involution_labels` | [Borel](Paper1/Borel.lean) |
| Section 7.2 | `exists_open_tests`, `IsPresentation.exists_invariant` | [Borel](Paper1/Borel.lean) |
| Section 7.3, the restriction to `Y` is Borel | `IsPresentation.borelPerfectMatching`, `IsPresentation.exists_borelPerfectMatching` | [Borel](Paper1/Borel.lean) |
| Section 7.3, first proof of Theorem B | `theoremB_first_proof` | [FirstProof](Paper1/FirstProof.lean) |
| Section 7.4, Step 1 | `exists_sparse_cover` | [Borel](Paper1/Borel.lean) |
| Section 7.4, Step 2 | `exists_meeting` | [Borel](Paper1/Borel.lean) |
| Section 7.4, Steps 1 and 2 together | `exists_cutoffs`, `IsPresentation.exists_sparse_invariant` | [TheoremB](Paper1/TheoremB.lean) |
| Section 7.4, Step 3 | `theoremB_of_presentation` | [TheoremB](Paper1/TheoremB.lean) |
| Section 7.4, the removal lemma [KL23, Lemma 3.5] as quoted there | `ExtendsOverBall`, `removal_lemma` | [Removal](Paper1/Removal.lean) |
| Section 7.4, direct proof, the Borel choice of an edge | `Successful`, `IsPresentation.measurableSet_successful`, `IsPresentation.exists_borel_choice` | [DirectProof](Paper1/DirectProof.lean) |
| Section 7.4, direct proof of Step 3, and Theorem B from it | `IsPresentation.direct_step3`, `theoremB_direct` | [DirectProof](Paper1/DirectProof.lean) |
| Section 7.5, matching one side | `theoremB_one_side` | [Consequences](Paper1/Consequences.lean) |
| Section 7.5, Baire paradoxical decompositions | `baire_paradox`, `baire_decomposition` | [BaireParadox](Paper1/BaireParadox.lean) |
| Section 8.1, decompositions into copies | `IsDecomposition` | [Copies](Paper1/Copies.lean) |
| Section 8.1, the graph and the count | `copyGraph`, `hallOn_copyGraph` | [Copies](Paper1/Copies.lean) |
| Section 8.1, the same request in two target copies | `two_requests` | [WorkedExamples](Paper1/WorkedExamples.lean) |
| Section 8.1, clopen decompositions from expansion | `clopen_decomposition` | [Decomposition](Paper1/Decomposition.lean) |
| Section 8.2, invariant probabilities and amenable groups | `IsFinAddProb`, `HasInvariantProb`, `IsAmenable` | [Tarski](Paper1/Tarski.lean) |
| Section 8.2, free actions | `IsFreeAction`, `isFreeAction_iff` | [Tarski](Paper1/Tarski.lean) |
| Section 8.2, the mass computation | `IsDecomposition.not_hasInvariantProb` | [Tarski](Paper1/Tarski.lean) |
| Section 8.2, the sets `F_{K,n}` and the ultrafilter | `exists_almost_invariant` | [Tarski](Paper1/Tarski.lean) |
| Section 8.2, expansion | `exists_expansion`, `exists_symmetric_expansion` | [Tarski](Paper1/Tarski.lean) |
| Theorem 8.1 | `Printed.theorem81`, `theorem81` | [Printed](Paper1/Printed.lean), [Tarski](Paper1/Tarski.lean) |
| Corollary 8.2 | `Printed.corollary82_nonamenable`, `corollary82_nonamenable`, `corollary82_amenable` | [Printed](Paper1/Printed.lean), [Tarski](Paper1/Tarski.lean) |
| Section 8.3, means and the action on `βX` | `HasInvariantMean`, `HasInvariantMeasure`, `smul_unit` | [Means](Paper1/Means.lean) |
| Section 8.3, averages over the sets `F_{K,n}` | `exists_mean` | [Means](Paper1/Means.lean) |
| Corollary 8.3 | `Printed.corollary83`, `corollary83`, `corollary83_free` | [Printed](Paper1/Printed.lean), [Means](Paper1/Means.lean) |
| Section 8.3, countable groups with a topology | `invariantMean_iff_amenable` | [Means](Paper1/Means.lean) |
| Section 8.4, the two definitions | `Equidecomposable`, `Paradoxical` | [Equidecomposition](Paper1/Equidecomposition.lean) |
| Section 8.4, the sets `S` and `S'` | `Expands.trans_cover`, `Expands.cover_trans` | [Equidecomposition](Paper1/Equidecomposition.lean) |
| Section 8.4, the two tagged copies | `Tagged`, `pairLabel` | [Equidecomposition](Paper1/Equidecomposition.lean) |
| Corollary 8.4 | `Printed.corollary84`, `corollary84` | [Printed](Paper1/Printed.lean), [Equidecomposition](Paper1/Equidecomposition.lean) |
| Section 8.5, the graph, its degree and the boundary `∂E` | `generatorGraph`, `ncard_neighbors_generatorGraph`, `boundary`, `ncard_boundary` | [Schreier](Paper1/Schreier.lean) |
| Section 8.5, the two bounds for the boundary | `card_leave_mul`, `card_leave_prod`, `exists_isoperimetric`, `card_le_cut`, `card_le_cut_of_free` | [Schreier](Paper1/Schreier.lean) |
| Section 8.5, counting the edges of a test | `generator_tutteMargin` | [Schreier](Paper1/Schreier.lean) |
| Corollary 8.5 | `Printed.corollary85`, `Printed.corollary85_involution`, `corollary85`, `corollary85_involution` | [Printed](Paper1/Printed.lean), [Schreier](Paper1/Schreier.lean) |
| Section 8.5, a triangle and trees | `triangle85`, `isAcyclic_freeGenerators` | [NoSides](Paper1/NoSides.lean) |
| Section 8.5, the specified triangle on `1, b, ab` | `free_triangle` | [WorkedExamples](Paper1/WorkedExamples.lean) |
| Section 8.5, the example without clopen sides | `example85`, `example_generators` | [NoSides](Paper1/NoSides.lean), [Audit](Paper1/Audit.lean) |
| Section 9.1, systems of equations and extensions | `SetExpr`, `System`, `Solves`, `IsExtension` | [Systems](Paper1/Systems.lean) |
| Section 9.1, the spaces of actions and of minimal actions | `Act`, `minimalActions`, `tendsto_iff_uniform`, `isGδ_minimalActions` | [Actions](Paper1/Actions.lean) |
| Section 9.1, neighborhoods, and solvability is open | `exists_small_cover`, `tendsto_iff`, `Act.isOpen_solvable` | [Actions](Paper1/Actions.lean) |
| Theorem 9.1 | `Act.SolutionsSuffice`, `theorem91`, `theorem91_minimal` | [Theorem91](Paper1/Theorem91.lean) |
| Section 9.1, approximation for one system | `exists_homeomorph_near`, `exists_minimal_subset`, `mem_closure_solvable` | [Theorem91](Paper1/Theorem91.lean) |
| Section 9.1, the category argument | `exists_generic`, `exists_generic_actions` | [Theorem91](Paper1/Theorem91.lean) |
| Section 9.1, encoding an arbitrary solution | `CodeSpace`, `exists_extension_of_solution` | [Coding](Paper1/Coding.lean), [Theorem91](Paper1/Theorem91.lean) |
| Section 9.1, variant with an invariant probability | `theorem91_measured`, `isClosed_measuredActions` | [Measured](Paper1/Measured.lean) |
| Section 9.2, presentations | `Presentation`, `IsMatchingCover` | [Presentations](Paper1/Presentations.lean) |
| Section 9.2, the equations of a matching | `matchingSystem`, `exists_cover_iff` | [Presentations](Paper1/Presentations.lean) |
| Section 9.2, ordinary matchings, and one label for each edge | `Hall`, `exists_matching_of_hall`, `exists_matching_of_hall_both`, `exists_cover_of_matching` | [Ordinary](Paper1/Ordinary.lean) |
| Corollary 9.2 | `corollary92`, `OrdinaryTestsSuffice` | [Corollary92](Paper1/Corollary92.lean) |
| Section 9.3, `p_m(X)` and `t_m(Γ)` | `pieceNumber` | [Corollary93](Paper1/Corollary93.lean) |
| Section 9.3, lists of allowed pairs, and combining pieces | `IsCopies`, `isDecomposition_iff_isCopies`, `IsCopies.isDecomposition`, `pieceNumber_eq_iInf_lists` | [Corollary93](Paper1/Corollary93.lean) |
| Corollary 9.3 | `Printed.corollary93_pieces`, `corollary93`, `corollary93_pieces` | [Printed](Paper1/Printed.lean), [Corollary93](Paper1/Corollary93.lean) |
| Section 9.3, Example, the free subgroup | `exists_syllables`, `injective_conjugateHom`, `injective_lift_conjugate` | [Syllables](Paper1/Syllables.lean), [FreePieces](Paper1/FreePieces.lean) |
| Section 9.3, Example, the pieces | `pieceNumber_of_free`, `corollary93_free` | [FreePieces](Paper1/FreePieces.lean) |
| Section 9.4, the fixed data and the space of tuples | `SideData`, `Tuples`, `tendsto_iff_uniform` | [Tuples](Paper1/Tuples.lean) |
| Section 9.4, the free product, the involutions, and the space is Polish | `Flips`, `swap`, `isClosedEmbedding_action` | [Flips](Paper1/Flips.lean), [Tuples](Paper1/Tuples.lean) |
| Section 9.4, approximation, and the category argument | `Extends`, `mem_closure_of_cover`, `exists_generic_tuples` | [TupleLimits](Paper1/TupleLimits.lean) |
| Section 9.4, forests and words without returns | `IsForest`, `isForest_iff`, `isGδ_isForest` | [TupleForests](Paper1/TupleForests.lean) |
| Section 9.4, invariant probabilities of a tuple | `HasInvariantProb`, `invariant_iff`, `isOpen_noInvariantProb` | [Proposition94](Paper1/Proposition94.lean) |
| Section 9.4, keep only pairs meeting a clopen request | `ClopenMatchingOn.ambient_cover`, `IsMatchingCover.clopenMatchingOn` | [Coverage](Paper1/Coverage.lean) |
| Section 9.4, equivalence and relative openness | `SideData.matchable_iff`, `SideData.isOpen_clopenMatchingOn` | [Coverage](Paper1/Coverage.lean) |
| Proposition 9.4 | `MatchingsSuffice`, `proposition94`, `proposition94_forest`, `proposition94_noInvariant` | [Proposition94](Paper1/Proposition94.lean) |
| Proposition 9.4, examples for the two restricted spaces | `example94`, `example94_noInvariant`, `example94_generic_noInvariant` | [Examples94](Paper1/Examples94.lean), [ForestExample](Paper1/ForestExample.lean), [Audit](Paper1/Audit.lean) |
| Section 9.4, the count at the end | `IsForest.card_add_components_le`, `IsForest.hall`, `proposition94_regular` | [TupleForests](Paper1/TupleForests.lean), [Proposition94](Paper1/Proposition94.lean) |
| The same count for a constant number of labels or neighbors | `IsForest.ncard_neighbors`, `ncard_neighbors_of_isAcyclic` | [TupleForests](Paper1/TupleForests.lean), [Forests](Paper1/Forests.lean) |
| Section 9.5, including the specified orbits in `D` | `prescribed_orbits` | [Coverage](Paper1/Coverage.lean) |
| Section 9.5, uncountably many relatively clopen subsets of `D` | `many_relative_clopens` | [Coverage](Paper1/Coverage.lean) |
| Theorem 9.5 | `Printed.theorem95`, `theorem95`, `IsFineExtension` | [Printed](Paper1/Printed.lean), [Theorem95](Paper1/Theorem95.lean) |
| Theorem 9.5, part 3 on all of `Y` | `tutte_full`, `hall_one_side_full`, `hall_both_sides_full` | [Theorem95](Paper1/Theorem95.lean) |
| Section 9.5, the countable family | `familyStage`, `family`, `exists_member_solution` | [SingletonFibers](Paper1/SingletonFibers.lean) |
| Section 9.5, the map `ι` is continuous, and the lifts form a copy of `D` | `continuous_lift`, `isEmbedding_lift` | [Coding](Paper1/Coding.lean), [SingletonFibers](Paper1/SingletonFibers.lean) |
| Section 9.5, clopen sets as finite unions of basic cylinders | `exists_cylinder`, `trace_of_isClopen`, `exists_trace` | [Coding](Paper1/Coding.lean), [SingletonFibers](Paper1/SingletonFibers.lean) |
| Section 9.5, every clopen set is one of the sets `Y_B` | `exists_eq_coord` | [SingletonFibers](Paper1/SingletonFibers.lean) |
| Section 9.5, singleton fibers are generic | `singleton_fibers_generic` | [Theorem95](Paper1/Theorem95.lean) |
| Section 9.5, isolated points, freeness, minimality | `not_isOpen_singleton`, `IsExtension.isFreeAction`, `isMinimal` | [Fibers](Paper1/Fibers.lean) |
| Section 9.5, paradoxical extensions | `example_compact_copies` | [Examples9](Paper1/Examples9.lean) |
| Section 9.6, solutions descend | `exists_solution_of_extension`, `IsFineExtension.of_extension` | [Fibers](Paper1/Fibers.lean), [Descent](Paper1/Descent.lean) |
| Section 9.6, when a matching descends | `isClosed_image_of_fibers`, `Presentation.descends_iff` | [Descent](Paper1/Descent.lean) |
| Section 9.6, the 3-adic integers | `example96` | [Descent](Paper1/Descent.lean) |
| Tutte's theorem for locally finite graphs [Tut50] | `exists_matching_of_tutte` | [TutteLF](Paper1/TutteLF.lean) |
| Presentation by Borel involutions [KST99, Proposition 4.10], for locally finite graphs | `exists_presentation` | [Involutions](Paper1/Involutions.lean) |
| All Cantor spaces are homeomorphic (used in Section 9.1) | `IsCantor`, `nonempty_homeomorph` | [Cantor](Paper1/Cantor.lean) |

The last three rows are facts that the paper takes from the literature. Here they are proved. The first comes from the finite version in Mathlib, for all locally finite graphs at once. So Lean does not go from component to component as Section 1.1 does. The second needs Novikov's separation theorem, which is not in Mathlib and is proved in the same file (`borelSeparated_of_analytic`). The third is not in Mathlib either.

## What is not covered

- What the paper says about results in other papers. This includes Section 1.5 and the passage on earlier forms of Theorem 9.1, with the deductions sketched there. The results that the paper uses are proved here. The way it quotes [KL23, Lemmas 3.5 and 3.6] was compared with version 3 on arXiv through a web tool, and it agrees. The other quotations were not compared with the originals.
- The companion notes.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build Paper1
lake env lean --run ../../../tools/check_lean_imports.lean Paper1
lake env lean --run ../../../tools/check_lean.lean Paper1
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
