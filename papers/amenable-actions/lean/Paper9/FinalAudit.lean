import Paper9.PrintedExtensions
import Paper9.TypeExamples
import Paper9.GTypeExample
import Paper9.GTypeCharts
import Paper9.BinaryTests
import Paper9.PrintedFamilies
import Paper9.CutWordChecks
import Paper9.CutRemainder
import Paper9.GermRepresentatives
import Paper9.PrintedCases
import Paper9.NearSequences
import Paper9.AFFlipCylinders
import Paper9.AFFlipStabilizers
import Paper9.LampFree
import Paper9.AFUnionGerms
import Paper9.AFLevelsIff
import Paper9.TowerStatements
import Paper9.StabilizerExactCases
import Paper9.AFConverse
import Paper9.CutMotion
import Paper9.MainStatements
import Paper9.OrbitGConditionCases
import Paper9.OrbitGProductExample
import Paper9.AFTheoremD
import Paper9.Audit
import Paper9.BitExample
import Paper9.CoverFinal
import Paper9.CoverPackPieces
import Paper9.GermResults
import Paper9.OrbitGFinish
import Paper9.OrbitGStatements
import Paper9.CutChecks
import Paper9.StabilizerResults
import Paper9.TowerNoBoundary
import Paper9.WorldFinal

/-! Axiom reports for the numbered statements. Section 5 has
additional tests in Audit. -/
namespace Paper9

#print axioms theoremA
#print axioms theoremBa
#print axioms theoremBb'
#print axioms theoremC
#print axioms theoremD_AF
#print axioms theoremD
#print axioms theoremE'
#print axioms theoremFa'
#print axioms theoremFb'
#print axioms theoremFc'
#print axioms theoremGa'
#print axioms theoremGa_poly'
#print axioms theoremGa_abelian'
#print axioms theoremGb'
#print axioms theoremGc'
#print axioms theoremH
#print axioms theoremH_weiss
#print axioms Cut.lemma1
#print axioms Cut.lemma2
#print axioms Cut.proposition3
#print axioms Cut.Law.proposition3
#print axioms Cut.lemma4
#print axioms Germ.lemma5
#print axioms Germ.lemma6
#print axioms Germ.proposition7a
#print axioms Germ.proposition7b
#print axioms Germ.proposition8
#print axioms theorem9
#print axioms Absorb.lemma12
#print axioms Absorb.lemma13
#print axioms Absorb.proposition14
#print axioms Absorb.theorem15
#print axioms Absorb.lemma16
#print axioms Tower.lemma17
#print axioms Tower.lemma18
#print axioms Tower.lemma19_general
#print axioms Tower.proposition20
#print axioms lemma21
#print axioms theorem22
#print axioms Embed.proposition23
#print axioms corollary24
#print axioms Embed.Strata.lemma25
#print axioms lemma26
#print axioms lemma27
#print axioms lemma28
#print axioms OrbitG.lemma29
#print axioms OrbitG.lemma29_real
#print axioms OrbitG.finite_torsion'
#print axioms Cut.four_three
#print axioms OrbitG.lemma30a
#print axioms OrbitG.lemma30b
#print axioms OrbitG.proposition31N
#print axioms OrbitG.corollary32N
#print axioms OrbitG.lemma33a
#print axioms OrbitG.lemma33b
#print axioms OrbitG.lemma33c
#print axioms proposition34
#print axioms proposition34_local'
#print axioms Bits.example34

#print axioms Cut.word_bound
#print axioms Cut.Etale.ArrowPacking.bisection
#print axioms Germ.lemma6'
#print axioms theoremD_converse
#print axioms AFFlip.example4
#print axioms proposition23'
#print axioms corollary24'
#print axioms OrbitG.free_condition
#print axioms OrbitG.locally_finite_condition
#print axioms OrbitG.Product.example95'
#print axioms Bits.example34'

#print axioms lemma18'
#print axioms proposition20'
#print axioms lemma25'
#print axioms lemma25a
#print axioms lemma25b
#print axioms lemma25c
#print axioms lemma33c'

#print axioms AFTower.levels
#print axioms IsAF.levels

#print axioms aftower_iff_levels
#print axioms AFTower.compatible

#print axioms LampInterval.free_dimension
#print axioms LampInterval.property_q
#print axioms free_lamplighter
#print axioms IsAF.germs
#print axioms single_germs

#print axioms AFFlip.example4_stabilizers
#print axioms Absorb.lemma12_full
#print axioms Absorb.Split.join
#print axioms Absorb.Split.outside

#print axioms Printed.theoremA
#print axioms Printed.theoremBa
#print axioms Printed.no_rows
#print axioms Printed.lemma1
#print axioms Printed.lemma2
#print axioms Printed.proposition3
#print axioms Printed.lemma4
#print axioms Printed.theoremH_weiss
#print axioms Cut.packing_iff_remainder
#print axioms Germ.PartialGerms.link
#print axioms Germ.Atlas.representatives
#print axioms Germ.lemma6_partial
#print axioms AFFlip.cylinder_mass
#print axioms OrbitG.near_iff_sequences

#print axioms Cut.Types.theoremA
#print axioms Cut.Types.theoremBa
#print axioms Printed.theoremBb
#print axioms clopen_iff_finite_coordinates
#print axioms binary_finite_tests
#print axioms Printed.local_product
#print axioms Printed.central_product
#print axioms Printed.local_central
#print axioms Printed.local_abelian_product
#print axioms Printed.free_first
#print axioms Printed.Gb_finite_factor
#print axioms Printed.Gb_poly
#print axioms Printed.Gc_abelian
#print axioms Printed.both_families
#print axioms Cut.Types.mk_eq
#print axioms Cut.Types.mk_add
#print axioms Cut.Types.mk_rows
#print axioms Cut.Types.mk_le
#print axioms Cut.Types.le_iff_add
#print axioms Cut.Types.add_mono
#print axioms Cut.Types.common
#print axioms Cut.Types.packs_iff
#print axioms Cut.Types.eq_iff
#print axioms Cut.Types.clopen_iff
#print axioms Cut.Types.clopen_eq_iff
#print axioms Cut.Types.proposition3_borel
#print axioms Cut.Types.proposition3_clopen
#print axioms Cut.Types.failure_witness
#print axioms Cut.Types.empty_type
#print axioms Cut.Types.point_borel
#print axioms Cut.Types.point_clopen
#print axioms Cut.Types.point_three
#print axioms Cut.Types.two_not_one
#print axioms Cut.short_parameters
#print axioms Cut.budget_eq
#print axioms Cut.word_bound_with
#print axioms Cut.stack_word_bound
#print axioms Cut.four_three_word_bound
#print axioms Cut.WordChecks.nonempty_word
#print axioms Cut.Etale.finite_range_section
#print axioms Cut.Etale.greatest_variation
#print axioms Cut.Etale.reiterFunction_iff
#print axioms Cut.Etale.topAmenable_iff_l1
#print axioms Cut.Etale.ample_iff
#print axioms Cut.Etale.locallyCompact_ample_iff
#print axioms Cut.Etale.common_units
#print axioms Cut.Etale.bijective_iff
#print axioms Cut.Etale.Charts.to_arrow
#print axioms Cut.Etale.ArrowPacking.to_charts
#print axioms Cut.Etale.units_eq_charts
#print axioms Cut.Etale.units_le_charts
#print axioms Cut.Etale.units_eq
#print axioms Cut.Etale.units_add
#print axioms Cut.Etale.units_nsmul
#print axioms Cut.Etale.units_le
#print axioms Cut.Etale.units_algebraic
#print axioms Cut.Etale.ReiterChecks.uniform
#print axioms Cut.Etale.ReiterChecks.sharp
#print axioms Cut.Etale.ReiterChecks.fails_below_one
#print axioms Cut.Etale.ReiterChecks.comparison
#print axioms Cut.Etale.ReiterChecks.no_double
#print axioms Printed.small_boundary
#print axioms Printed.direct_product
#print axioms Printed.locally_finite_germs

#print axioms Edition.finite_proper
#print axioms Edition.free_test
#print axioms Edition.compact_charts
#print axioms Edition.arbitrary_quota
#print axioms Edition.make_graphs
#print axioms Edition.lemma6
#print axioms Edition.proposition7a
#print axioms Edition.proposition8
#print axioms Edition.theorem9
#print axioms Edition.lemma12
#print axioms Edition.proposition14
#print axioms Edition.lemma18
#print axioms Edition.lemma19

end Paper9
