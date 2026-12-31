import Paper10.CompletedHall
import Paper10.CompletedMatching
import Paper10.CompletedRemarks
import Paper10.CompletedSides
import Paper10.Completion
import Paper10.Examples
import Paper10.FirstLayer
import Paper10.Hyperfinite
import Paper10.MatchingRemarks
import Paper10.MomentConverse
import Paper10.RatioTutte
import Paper10.Remarks
import Paper10.ZeroDegree

/-!
# Paper 10: the axioms behind the main statements

The numbered results come first, in the order of the paper. The other formulas and remarks follow by section. The last part lists the examples
that satisfy the hypotheses. Every line prints only Lean's three standard axioms.
-/

namespace Paper10

section Numbered

#print axioms theoremA_a
#print axioms theoremA_b
#print axioms lemma1
#print axioms lemma2
#print axioms proposition3
#print axioms proposition3_completed
#print axioms lemma4
#print axioms lemma5
#print axioms Stage.lemma6
#print axioms proposition7
#print axioms proposition7_completed
#print axioms proposition8
#print axioms proposition8_completed
#print axioms lemma9_a
#print axioms lemma9_a_completed
#print axioms lemma9_b
#print axioms lemma9_b_completed
#print axioms proposition10
#print axioms proposition11
#print axioms proposition11_three
#print axioms proposition12
#print axioms proposition13
#print axioms proposition14
#print axioms proposition14_completed

end Numbered

section Sections

-- Section 1
#print axioms MPRel.IsFam.count_eq_measure
#print axioms MPRel.IsFam.exists_transversal
#print axioms omega_le_of_matching
#print axioms omega_le_of_matching_completed
#print axioms expands_iff
#print axioms strictTutte_iff
#print axioms tutteGap_iff
#print axioms exists_borel_matching
#print axioms measure_independent_le
#print axioms measure_independent_le_completed
#print axioms forest_neighbors
-- Section 2
#print axioms MPRel.lemma1
#print axioms cut_symm
#print axioms MPRel.IsFam.count_eq
#print axioms MPRel.exists_null
-- Section 3
#print axioms rotation_example
#print axioms powerGraph_triangle
-- Section 4
#print axioms lemma4_paths
#print axioms eLen_partner
#print axioms card_tail
#print axioms tail_adj
#print axioms family_grows
-- Section 5
#print axioms ae_infinite
#print axioms measure_singleton_eq_zero
#print axioms disjoint_od_iff
#print axioms Stage.measure_tail
#print axioms Stage.long_path
#print axioms Stage.clus_eq
#print axioms Stage.no_edge
#print axioms Stage.measure_allT
#print axioms Stage.tail_le
#print axioms Stage.adj_even_place
-- Section 6
#print axioms setLIntegral_le
#print axioms Stage.clusters_le
-- Section 7
#print axioms pathBound_le
#print axioms short_path_log
#print axioms short_path_log_completed
#print axioms formula21
#print axioms sum_pathBound_ne_top
#print axioms avgE_le_crude
#print axioms sum_crude
-- Section 8
#print axioms formula23
#print axioms Critical.exists_matching
#print axioms formula25
#print axioms exists_matching_miss
#print axioms formula27
-- Section 9
#print axioms two_sides_completed
#print axioms lap_firstLayer_le_zero
#print axioms integral_firstLayer_le
#print axioms firstLayer_centered_le
#print axioms lowest_le_firstLayer
#print axioms spectralBound_lt_first
#print axioms cut_sUnion_eq
#print axioms expands_of_gap
#print axioms gap_matching
#print axioms strictTutte_of_ratio
#print axioms triangle_example
#print axioms tutteGap_of_strictTutte
#print axioms tutteGap_of_regular
#print axioms regular_matching
#print axioms bipartite_matching
#print axioms transitive_matching
#print axioms cayleyIso
#print axioms kesten
#print axioms bernoulli_gap
#print axioms cayley_matching
#print axioms factor_matching
#print axioms not_strictTutte_of_two_sides
#print axioms not_strictTutte_of_two_sides_completed
#print axioms spectralBound_values
#print axioms vOf_div_wOf
#print axioms factors_strictAnti
#print axioms choice_of_t
#print axioms ratio_matching
-- Section 10
#print axioms volume_contributes
#print axioms clique_exact_counts
#print axioms exchange
#print axioms strict_or_matching
#print axioms sum_cost_iff
#print axioms powerGraph_reachable
#print axioms powerGraph_hyperfinite
#print axioms sumAt_endSum
#print axioms signless_eq
#print axioms adjoint
#print axioms sumAt_matching
#print axioms external_edges
#print axioms tutte_berge

end Sections

section Examples

#print axioms ZeroDegree.expansion
#print axioms ZeroDegree.outgoing
#print axioms ZeroDegree.noCover
#print axioms ZeroDegree.noGap

#print axioms example_theoremA
#print axioms example_propositionTen
#print axioms example_propositionEleven
#print axioms example_propositionTwelve
#print axioms example_propositionThirteen
#print axioms example_propositionFourteen
#print axioms freeGroup_not_amenable

end Examples

end Paper10

#print axioms Paper10.edge_witness
#print axioms Paper10.selected_extension
