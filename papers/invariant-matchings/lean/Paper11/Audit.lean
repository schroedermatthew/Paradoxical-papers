import Paper11.ElementaryRules
import Paper11.Examples
import Paper11.LemmaThirteen
import Paper11.Statements

/-!
# Paper 11: the axioms behind the main statements

The numbered results come first, in the order of the paper. The other formulas and claims follow by section, and then the examples. Every line prints only Lean's three standard axioms.
-/

namespace Paper11

section Numbered

#print axioms theoremA
#print axioms theoremA_realization
#print axioms corollaryB
#print axioms corollaryC
#print axioms lemma1
#print axioms lemma2
#print axioms lemma2_last
#print axioms lemma3
#print axioms lemma4
#print axioms Sys.lemma5
#print axioms lemma6_one
#print axioms lemma6_two
#print axioms lemma6_three
#print axioms Par.proposition7_one
#print axioms Par.proposition7_two
#print axioms Par.proposition7_three
#print axioms Par.proposition7_four
#print axioms Par.proposition7_five
#print axioms Par.corollary8
#print axioms Par.lemma9
#print axioms lemma10
#print axioms Kind.lemma11
#print axioms Kind.lemma12
#print axioms Frame.lemma13
#print axioms lemma14
#print axioms lemma15
#print axioms Star.lemma16
#print axioms lemma17
#print axioms lemma18
#print axioms Star.lemma19
#print axioms Star.proposition20

end Numbered

section Sections

-- Section 1
#print axioms one_mem_of_colors
#print axioms colors_sharp
-- Section 2
#print axioms clopenSide_iff
#print axioms borelSide_iff
#print axioms perfect_iff
#print axioms addition
#print axioms complement_rule
#print axioms borelPerfect_inter
#print axioms exists_extension
#print axioms preserved_of_extension
#print axioms measure_side
#print axioms ae_used
#print axioms full_support_of_minimal
#print axioms necessary
#print axioms exists_depth
-- Section 3
#print axioms level_estimates
#print axioms figure1
#print axioms exists_table
#print axioms source_test
#print axioms endpoint_table
#print axioms endpoint_monoids
#print axioms endpoint_sharp
-- Section 4
#print axioms FillsOn.split
#print axioms FillsOn.exists_homeo
#print axioms FillsOn.sub_dirac
#print axioms FillsOn.iUnion
#print axioms exists_avoiding
#print axioms dense_family
-- Section 5
#print axioms topology_D
-- Section 6
#print axioms total_mass
#print axioms Par.baseCharge_cell
#print axioms bracket_values
-- Section 7
#print axioms Frame.xxPair_lift
#print axioms Frame.sides
#print axioms Frame.exists_infCell_homeo
#print axioms Frame.exists_two
#print axioms Frame.exists_join
#print axioms Frame.Join.formula3
-- Section 8
#print axioms Frame.Join.regular
#print axioms Frame.Join.minimal
#print axioms Frame.Join.fullSupport
#print axioms Frame.Join.mem_of_clopen
#print axioms Frame.mem_of_borel_slice
#print axioms Frame.entry_sums
#print axioms Frame.Join.spectra
#print axioms figure2
-- Section 9
#print axioms formula4
#print axioms witness
#print axioms figure3
#print axioms Reserve.value_true
#print axioms Reserve.value_false
#print axioms exists_star
#print axioms NewCoord.formula7
-- Section 10
#print axioms Star.val_arm
#print axioms Star.choices_space
#print axioms Star.dense_noCyc
#print axioms Star.card_act
-- Section 11
#print axioms qdist_eq
#print axioms qdist_mix_le
#print axioms qdist_mix_mids
#print axioms Star.lam_target
-- Section 12
#print axioms Preserved.formula12
#print axioms Star.exceptional_set_depends
-- Section 13
#print axioms Star.muV_sides
#print axioms Star.spectra
#print axioms Paint.baireSide_of_pieces
#print axioms Paint.bairePerfect_of_pieces
#print axioms borel_restrict_dvd
#print axioms corollaryC_core
#print axioms exists_realization

end Sections

section Examples

#print axioms opening_example
#print axioms degree_three_example

end Examples

end Paper11
