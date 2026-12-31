# Lean proofs for *Invariant choices, random averaging and smoothness*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Map of the proof

All names are relative to `InvariantSampling`. In the first five rows the file namespace is `Choices`. The rows on invariant menus use `Menus`.

| Manuscript | Lean file | Main declarations |
| --- | --- | --- |
| §§1–2, coherent answers, hyperfiniteness | [ChoicesDefs](InvariantSampling/ChoicesDefs.lean) | `Coherent`, `Success`, `Solvable`, `Hyperfinite` |
| §2, Lemma 1 | [ChoicesMerge](InvariantSampling/ChoicesMerge.lean) | `presentation`, `merging`, `lemma1` |
| §2, finite coloring, label counts and common labels | [ChoicesTokens](InvariantSampling/ChoicesTokens.lean) | `finiteColor`, `badOrders`, `card_tokens`, `commonWindow` |
| §2, Følner tests and finite partitions | [ChoicesFinite](InvariantSampling/ChoicesFinite.lean) | `rightFolner_iff_real`, `RightFolner.sum_bound_real`, `finite_partitions_real` |
| §2, both implications of A | [ChoicesHyper](InvariantSampling/ChoicesHyper.lean), [Choices](InvariantSampling/Choices.lean) | `avoid_everywhere`, `hyperfinite_solvable`, `solvable_hyperfinite`, `theoremA` |
| §1, enumeration | [EnumerationAll](InvariantSampling/EnumerationAll.lean), [General](InvariantSampling/General.lean) | `CountableBorel.listed`, `identity_first` |
| §3, topological realization and selection | [Involutions](InvariantSampling/Involutions.lean), [Realization](InvariantSampling/Realization.lean), [Crowded](InvariantSampling/Crowded.lean) | `Enumeration.involutions`, `realize`, `select`, `crowded` |
| §3, binary embedding | [Fork](InvariantSampling/Fork.lean), [Stages](InvariantSampling/Stages.lean), [Dichotomy](InvariantSampling/Dichotomy.lean) | `Fusion.chooseTurn`, `shrink`, `advance`, `limit`, `same`, `must_agree`, `Enumeration.glimmEffros` |
| §§3–5, manuscript hypotheses | [General](InvariantSampling/General.lean) | `CountableBorel.classifier`, `theoremB`, `bounded`, `theoremC`, `uniform` |
| §3, invariant choices and singleton menus | [MenusBasic](InvariantSampling/MenusBasic.lean) | `smooth_eventually`, `theoremB_12`, `theoremB_23` |
| §3, category and simultaneous capture | [MenusFusion](InvariantSampling/MenusFusion.lean), [MenusBaire](InvariantSampling/MenusBaire.lean) | `residual_fusion`, `capture_dense`, `borel_approx`, `invariant_zero_one`, `coordinate_constant`, `capture_all` |
| §3, reduction, saturation and full class | [Menus](InvariantSampling/Menus.lean) | `encode_tail`, `pullback_on_saturation`, `transfer`, `theoremB_31`, `theoremB` |
| §§1, 3, 4, classifier and interval formulations | [Statements](InvariantSampling/Statements.lean) | `smooth_iff`, `theoremB`, `IntervalLoss.agree`, `theoremC_interval` |
| §4, Borel kernels and entries | [AtomKernels](InvariantSampling/AtomKernels.lean) | `measurable_atom_joint`, `Enumeration.mass_by_first`, `measurable_iff_entries` |
| §4, total variation and the class sum | [Variation](InvariantSampling/Variation.lean), [Atoms](InvariantSampling/Atoms.lean) | `test_le`, `measurable_variation`, `variation_eq_class_sum` |
| §4, weights, tightness and invariant marginals | [Weights](InvariantSampling/Weights.lean), [AveragingTightness](InvariantSampling/AveragingTightness.lean) | `Scheme`, `tightness_iff`, `tightness_of_invariant`, `Scheme.expected_tail_tendsto` |
| §4, averages and the success event | [Rows](InvariantSampling/Rows.lean), [Events](InvariantSampling/Events.lean) | `Rows`, `Witness`, `average_prob`, `average_supported`, `average_mass`, `defect_as_sum`, `measurable_success`, `pair_fails` |
| §4, deterministic increasing choice | [Smooth](InvariantSampling/Smooth.lean) | `deterministic_average`, `smooth_indices`, `smooth_success` |
| §5, boundedness criterion of [CS] | [MenusUnbounded](InvariantSampling/MenusUnbounded.lean), [Statements](InvariantSampling/Statements.lean) | `Menus.Clock.prescribe`, `Menus.no_bound`, `bounded_of_selector`, `bounded_criterion` |
| §5, class split and delay coefficients | [Sides](InvariantSampling/Sides.lean), [Delay](InvariantSampling/Delay.lean) | `split_exists`, `coeff_measurable`, `coeff_ge`, `coeff_tendsto` |
| §5, contraction, convergence and (3) | [Balance](InvariantSampling/Balance.lean), [Lower](InvariantSampling/Lower.lean) | `balanced_contracts`, `delayed_bound`, `delayed_witness`, `balanced_half`, `delayed_separation`, `average_separation`, `initial_mass_le` |
| §5, integration, cutoffs and probability | [Averaging](InvariantSampling/Averaging.lean) | `Scheme.meanWeightsSeries`, `Scheme.invariantCutoff`, `Scheme.tail_markov`, `Scheme.blockTail_ae`, `averaging_bound` |
| §§4–5, Theorem C | [Criterion](InvariantSampling/Criterion.lean) | `RandomSuccess`, `obstructing_witness`, `theoremC_uniform`, `theoremC` |
| §6, finite classes and the easy witness | [Binary](InvariantSampling/Binary.lean), [BinaryRows](InvariantSampling/BinaryRows.lean) | `Binary.enumeration`, `Binary.exhaustion`, `Binary.tails_card`, `Binary.easyRows_atom`, `Binary.easyRows_success` |
| §6, recurrent binary sequences and the hard witness | [BinaryDelays](InvariantSampling/BinaryDelays.lean), [BinaryExample](InvariantSampling/BinaryExample.lean) | `Binary.u_exhausts`, `Binary.no_bound`, `Binary.dichotomy`, `Binary.hard_rows`, `Binary.no_menus`, `Binary.one_witness_is_insufficient` |
| §6, local selection without class tightness | [LocalChoice](InvariantSampling/LocalChoice.lean) | `FiniteExhaustion.local_indices`, `uniformRows_success`, `local_selection_not_tight` in that namespace |

## Conventions and limits

- Time and row indices in Lean start at zero. The list bound at index n uses the factor 2^(n+1). Alphabets are named by finite ordinals. The two formulations of Borel lists use membership tests and finite-valued functions respectively. The enumeration need only cover each class. None of the arguments needs the identity as its first map.
- The Baire proof works with basic open sets and countable families of dense tests. It proves the zero-one and simultaneous capture statements used here. It does not develop a general theory of the finer topology.
- Weights use the mass of the initial segment of length H. The proof of `tightness_iff` identifies this with the vanishing supremum of the remaining expected mass. The norm is twice the one-sided supremum of mass differences. Its equality to the atomic sum and the kernel measurability equivalence are proved above.
- The helper `Loss` uses a real function. An interval loss is extended constantly past the endpoints. Only values on the interval occur in a defect. The deterministic search starts after index zero and thus may skip the first row. Zero delays on singleton classes leave their unique probability measure unchanged.
- In the binary example indexing the positions and the ones from zero translates the n-th one by one place. The finite exhaustion permits the empty prefix. Its classes at prefix length k have exactly 2^k points.
- The formal proofs address the mathematics, excluding provenance, the bibliography, comparisons with outside work and priority. The historical discussion in §7, including the report of another preprint’s claim, is outside this scope. The [audit](InvariantSampling/Audit.lean) includes finite and one-point examples. The binary example disproves the variant of C requiring only one successful witness.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build InvariantSampling
lake env lean --run ../../../tools/check_lean_imports.lean InvariantSampling
lake env lean --run ../../../tools/check_lean.lean InvariantSampling OccasionalBounds Paper1
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
