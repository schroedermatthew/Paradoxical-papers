# Lean proofs for *Small values of integer polynomials at a p-adic integer*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

The [root](PadicSeparation.lean) imports every file below. Declaration names are relative to `PadicSeparation`.

| Paper | File | Declarations and scope |
| --- | --- | --- |
| §1, coefficients and valuations | [Basic](PadicSeparation/Basic.lean) | `ν`, `digits`, `le_ν`, `maxVal` and `V` use extended natural values. |
| §1, polynomial model | [Polynomials](PadicSeparation/Polynomials.lean) | `allowed_iff` and `maxVal_eq` connect vectors with integer polynomials and their coefficient bound. |
| Theorem 1, (1) and lower estimate | [Lower](PadicSeparation/Lower.lean) | `pigeonhole`, `threshold_exact`, `theorem1_lower`, `lower_floor`, `lower_eventually`. The last result bounds every sufficiently late finite normalized value from below. |
| §1, measurability and limits | [Limits](PadicSeparation/Limits.lean) | `measurable_ν`, `measurable_V`, `measurable_L`, `liminf_lower`, `theorem1_left` and `L_mono` treat the extended limsup. |
| §1, example | [Binary](PadicSeparation/Binary.lean) | `binary_value`, `binary_example` give equality at 2 for every allowed degree. |
| §2 and §4.2 | [Mahler](PadicSeparation/Mahler.lean) | `root_formula`, `M_mul`, `M_ge`, `factor_bound`, `small_finite`, `large_count`. The last bound counts multiplicity. |
| §2, (6)–(7) | [TestRoots](PadicSeparation/TestRoots.lean), [Conjugates](PadicSeparation/Conjugates.lean), [UpperValues](PadicSeparation/UpperValues.lean), [Evaluations](PadicSeparation/Evaluations.lean) | The auxiliary polynomial, pairing and product estimates give the evaluation bounds. |
| Lemma 2 | [Profiles](PadicSeparation/Profiles.lean), [Grid](PadicSeparation/Grid.lean), [Cells](PadicSeparation/Cells.lean), [BinCost](PadicSeparation/BinCost.lean), [FactorCount](PadicSeparation/FactorCount.lean) | The finite code, its injectivity and the count give (5). |
| §3, (8)–(9) | [Resultants](PadicSeparation/Resultants.lean), [Pairs](PadicSeparation/Pairs.lean), [Vandermonde](PadicSeparation/Vandermonde.lean), [Magnitude](PadicSeparation/Magnitude.lean), [Specialize](PadicSeparation/Specialize.lean), [DiscRoot](PadicSeparation/DiscRoot.lean), [DiscBound](PadicSeparation/DiscBound.lean) | The resultant, determinant estimate, specialization in the constant term and the product of the root differences for an adjoined root (`discr_root`) give the two discriminant formulas. |
| §§3–4, Lemma 3 and (14) | [Linear](PadicSeparation/Linear.lean), [Loss](PadicSeparation/Loss.lean), [Discriminants](PadicSeparation/Discriminants.lean) | The linear case, sharp logarithmic estimate and root distance give the uniform bound. |
| §3.2, Lemma 3 | [Newton](PadicSeparation/Newton.lean) | `derivative_bound`, `newton_distance`, `lemma3_of_congruence` give (11) in squared norm form given (9) and strict smallness. |
| §4.3, conditional conclusions | [Exceptional](PadicSeparation/Exceptional.lean) | `simultaneous_of_estimates`, `dimension_of_estimates`, `common_exception_of_estimates` assume the three explicit inequalities in `Estimates`. |
| §5, (16) | [Precision](PadicSeparation/Precision.lean) | `difference`, `equal_iff`, `separates_iff`, `precision_eq`, `separation_count`, `corollary6_finite`. The radius is at least one. |
| §4.1, (12) | [Centers](PadicSeparation/Centers.lean), [Cylinders](PadicSeparation/Cylinders.lean), [Radius](PadicSeparation/Radius.lean) | `mem_centers`, `centers_card`, `cyl_diam`, `cyl_measure`, `radius_le`, `by_degree` count the actual roots and use the ceiling of the printed precision. |
| Lemma 4 | [Cost](PadicSeparation/Cost.lean), [Tails](PadicSeparation/Tails.lean), [Cover](PadicSeparation/Cover.lean) | `degree_cost`, `summable_cost`, `tail_cover`, `mem_exceptional`, `lemma4_null`, `lemma4_dim` prove the dyadic estimates given `FactorCount`. |
| §4.2, (15) | [Valuation](PadicSeparation/Valuation.lean), [Individual](PadicSeparation/Individual.lean) | `root_outside`, `constant_valuation`, `factor_step`, `eventually_individual` use `Discriminants`, the witnessing form of (9) and (14). |
| Proposition 5 | [Reduced](PadicSeparation/Reduced.lean), [Repeated](PadicSeparation/Repeated.lean), [Upper](PadicSeparation/Upper.lean) | `reduced_scale`, `charge_total`, `maximum_le`, `proposition5` give the upper limit. `estimates_of_inputs` supplies the premises of §4.3 from Lemmas 2 and 3. |
| §5, Corollary 6 | [Scales](PadicSeparation/Scales.lean), [PrecisionLimit](PadicSeparation/PrecisionLimit.lean), [Corollary](PadicSeparation/Corollary.lean) | `step_limit`, `even_limsup`, `precision_limsup`, `precision_dim`, `corollary6_of_estimates` prove the limit identity unconditionally and then transfer the two bounds. |
| §5, other multipliers | [Annuli](PadicSeparation/Annuli.lean), [Growth](PadicSeparation/Growth.lean), [Multipliers](PadicSeparation/Multipliers.lean) | Inversion on each annulus transfers the null dimension conclusion. The height and degree change is explicit. |
| Theorem 1 and Corollary 6 | [Main](PadicSeparation/Main.lean) | Theorem 1 uses the finite bound above and the simultaneous limit and dimension conclusions here. The same estimates give the unit bounds and the extension to other multipliers. |

## Boundary checks

The audit checks a concrete instance of (1), disproves the bound with the subtraction of one removed, tests a polynomial vanishing at zero and proves infinite precision at the unit 1.

## Scope

The conclusions in Main use additive Haar probability, expressed as a right translation invariant Borel probability on the p-adic integers. All auxiliary mathematical inputs to the upper estimates are proved.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build PadicSeparation
lake env lean --run ../../../tools/check_lean_imports.lean PadicSeparation
lake env lean --run ../../../tools/check_lean.lean PadicSeparation
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
