# Lean proofs for *Random increasing partitions of Borel graphs*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

Names below are in `RandomFinitePartitions`. Each link opens the source.

| Paper | Lean result | Scope |
| --- | --- | --- |
| §§1–2.1 | [Partition](RandomFinitePartitions/Partition.lean) · `Random`, `Random.ball_bound`, `tail`, `tail_increasing`, `tail_join`, `increasing_iff` | Joint measurability, finite classes, finite union estimate, (5), and equivalence of vanishing separation with almost sure eventual inclusion for increasing stages. |
| Lemma 1 | [Race](RandomFinitePartitions/Race.lean) · `coefficient`, `masses`, `agreement`, `phi_add` | From the earlier exponential formula proves the disagreement estimate, using total mass one and the exact min and max sums. |
| Lemma 1 | [Sampling](RandomFinitePartitions/Sampling.lean) · `Races.relation`, `Races.contained`, `Races.finite_bits`, `Races.separation`, `lemma1_of_races` | Builds the random relation, proves finite cells and (1) from `RaceInput`. Finite bit dependence of each label implies finite bit dependence of each class. |
| §2.3 | [Scales](RandomFinitePartitions/Scales.lean) · `one_scale`, `err_sum`, `theoremA_23`, `covers_component` | Product space, exact geometric tail for increasing balls and almost sure eventual success throughout each fixed component. |
| (6) | [Reps](RandomFinitePartitions/Reps.lean) · `representative`, `law_mass`, `law_kernel` | A Borel least representative gives a normalized probability kernel with defect at most twice the separation probability. |
| Theorem A | [Strict](RandomFinitePartitions/Strict.lean) · `theoremA_21`, `theoremA_32`, `theoremA_12`, `theoremA` | Metric form. Only (1) → (2) uses `Sampling`. |
| Theorem A | [Graph](RandomFinitePartitions/Graph.lean) · `GraphBalls.uniform`, `strict_iff`, `edge_iff`, `graph_23`, `graph_21`, `graph_theoremA` | Graph form. Derives uniform ball bounds from bounded degree and sums both estimates along paths. |
| Theorem B, rows | [Shape](RandomFinitePartitions/Shape.lean), [Tables](RandomFinitePartitions/Tables.lean), [Average](RandomFinitePartitions/Average.lean) · `Fixed.assign`, `Fixed.average` | Chooses rows consistently on finite classes, keeps the ambient support balls and averages with error at most twice the auxiliary cut probability. |
| Theorem B, partitions | [Menus](RandomFinitePartitions/Menus.lean), [Refinement](RandomFinitePartitions/Refinement.lean) · `Fixed.menus`, `Fixed.refine_parts` | Borel refinement by a countable product of finite-problem laws. The error is at most the auxiliary cut probability. |
| Theorem B, Corollary 2 | [Optima](RandomFinitePartitions/Optima.lean), [Fixed](RandomFinitePartitions/Fixed.lean) · `Fixed.comparison`, `Fixed.equation7`, `Fixed.theoremB`, `Fixed.corollary2` | Both identities at fixed radii from `PairEstimates`. Starting from u-amenability or strict Borel amenability also uses `Sampling`. |
| Proposition 3 | [Fixed](RandomFinitePartitions/Fixed.lean), [Order](RandomFinitePartitions/Order.lean), [Uniform](RandomFinitePartitions/Uniform.lean) · `Fixed.proposition3_first`, `Fixed.chance`, `Fixed.proposition3_second` | First bound unconditional. Proves the second for uniform finite lists given `Fixed.Rounding`, including the exact first-label probability and diameter bound. |
| §3.2, special case | [CommonCenter](RandomFinitePartitions/CommonCenter.lean) · `Fixed.common_center` | If every support ball contains a common point, the rounding condition holds and both relevant optima are zero. |
| Proposition 4 | [Strict](RandomFinitePartitions/Strict.lean) · `proposition4_back`, `proposition4` | Free stages imply amenability. The converse uses `Sampling`. |
| Theorem C | [Waiting](RandomFinitePartitions/Waiting.lean) · `all_of_joined`, `measurable_defect`, `waiting`, `theoremC_12`, `theoremC_23` | Class maxima give random bounds. Borel least waiting times in (11) come from the pointwise witness. |
| §4 after Theorem C | [Parameters](RandomFinitePartitions/Parameters.lean) · `Results.uniform_waiting` | One sequence has defect at most 2⁻ʲ on every radius-j ball for all positive j. Its measurable least waiting times satisfy `f x n ≤ n+1` for radius n+1 in (11). |
| Theorem C | [RandomBound](RandomFinitePartitions/RandomBound.lean) · `select_stage`, `few_errors`, `combine`, `theoremC_31`, `theoremC` | From a single bound, selects the rows and uses Borel–Cantelli on fibers, product measure and tail intersections. The return implication assumes `ParametricSampling`. |
| §§1–2.1 | [RawGraph](RandomFinitePartitions/RawGraph.lean) · `Adjacency.Graph.theoremA, Adjacency.Graph.corollary2` | From a symmetric Borel adjacency relation with finite, uniformly bounded degree, constructs finite Borel balls, their metric laws and the component setoid. |
| §2.2 | [Palette](RandomFinitePartitions/Palette.lean), [Copies](RandomFinitePartitions/Copies.lean), [Overlap](RandomFinitePartitions/Overlap.lean) · `Coupling.colors, Palette.total, Palette.bound` | Separate centers by countably many Borel colors at each height. Copy each entire probability row, then compare overlaps on the middle copies. |
| §2.2 | [Reports](RandomFinitePartitions/Reports.lean), [Round](RandomFinitePartitions/Round.lean), [Choose](RandomFinitePartitions/Choose.lean) · `Coupling.Report.total, select, plan` | Approximate the countable rows by positive integer counts on finite supports chosen jointly in the parameter and the vertex. |
| Lemma 1 | [TicketOrder](RandomFinitePartitions/TicketOrder.lean), [Compact](RandomFinitePartitions/Compact.lean) · `Coupling.finite_orders, joint` | Uniform permutations of replicated tickets give the required bound on each finite family. Compactness gives a common draw for every rational report. |
| Lemma 1 | [Bits](RandomFinitePartitions/Bits.lean), [Approx](RandomFinitePartitions/Approx.lean), [Decode](RandomFinitePartitions/Decode.lean) · `Coupling.Coins.fair, Coins.draw, Plan.relation, Plan.decided` | Dyadic words have exactly their fair probabilities. Approximate each coordinate by a finite prefix and prove pointwise finite control of the entire class. |
| §§2–4 | [Results](RandomFinitePartitions/Results.lean) · `Results.lemma1, parametric, sampling, theoremA, graphA, theoremB, corollary2, proposition4, theoremC` | Main conclusions. These discharge the hypotheses in Strict, Graph, Fixed and RandomBound. |
| §§2.3, 4 | [Strengthen](RandomFinitePartitions/Strengthen.lean), [Parameters](RandomFinitePartitions/Parameters.lean) · `Results.whole_ball, increasing_envelopes, listed, family, on_edges, metric_independence` | Single-scale fair-bit ball bounds and stagewise finite envelopes. Arbitrary standard Borel parameters, including the empty space. Pointwise edge convergence, class listing and independence of auxiliary geometry. |
| §3.1 | [RowMinimum](RandomFinitePartitions/RowMinimum.lean), [PartMinimum](RandomFinitePartitions/PartMinimum.lean) · `Fixed.row_minimum, part_minimum` | Closed projection over a compact parameter space proves both finite minima exist. The row argument works for arbitrary subsets. |
| Proposition 3 | [Greedy](RandomFinitePartitions/Greedy.lean), [Flat](RandomFinitePartitions/Flat.lean), [FiniteReport](RandomFinitePartitions/FiniteReport.lean), [Quantitative](RandomFinitePartitions/Quantitative.lean) · `Coupling.finite_palette, Palette.flat_bound, select_finite, uniform, Results.proposition3` | A single height, finite coloring, bounded denominators and a finite family of orders prove both estimates in (8), including the uniform-list assertion. |
| Example 5 | [Forest](RandomFinitePartitions/Forest.lean), [Inward](RandomFinitePartitions/Inward.lean) · `Example.forest, degree, average_lower, lower` | The free interval shift gives a four-regular forest. Orient joined edges toward their class representative. Their expected directed count forces separation of at least one half. |
| Example 5 | [Residues](RandomFinitePartitions/Residues.lean), [Rooted](RandomFinitePartitions/Rooted.lean), [Roots](RandomFinitePartitions/Roots.lean) · `Example.probability, Rooted.nested, Rooted.diameter, rooting` | Choose one root per orbit and cut by nested dyadic residues. Proves the exact probability and diameter bounds. |
| Example 5 | [Thin](RandomFinitePartitions/Thin.lean), [Weak](RandomFinitePartitions/Weak.lean), [ExampleFive](RandomFinitePartitions/ExampleFive.lean) · `Example.Thin.law, Rooted.finite_upper, Rooted.weak, example5, nonamenable` | A probability on countable vertex sets gives Borel sections and individual measurable pair tests. Both inequalities in (12) and failure of pointwise amenability follow. |
| §4, Proposition 4 and Theorem C | [General](RandomFinitePartitions/General.lean) · `Results.countable_borel` | Imports the proof of Borel enumeration and constructs admissible balls. The criterion also holds for every admissible geometry. |
| §§1 and 4 | [Illustrations](RandomFinitePartitions/Illustrations.lean) · `origin_fiber`, `adjacent_copies`, `fair_branch`, `edge_tolerance`, `harmonic_warning` | Infinite fiber, adjacent intervals, fair branch choice, geometric bound and independent divergent events. |
| Theorem A | [Strict](RandomFinitePartitions/Strict.lean) · `alongTower`, `theoremA_31` | Apply (6) at every stage for the return implication. |
| §§3–4 | [MetricBounds](RandomFinitePartitions/MetricBounds.lean) · `Results.propertyInf`, `uniformInf`, `uniformGeometry`, `chooseGeometry` | The two literal infimum identities and a uniform bound for the metric from any listing. |
| §§2–5 | [Printed](RandomFinitePartitions/Printed.lean) · `Printed.lemma1`, `theoremB`, `corollary2`, `propertyAtRadius`, `proposition3`, `proposition4`, `theoremC`, `example5` | Printed hypotheses and inequalities, including positive radii, the path argument for Property A and (12) for positive n. |

## Conventions and differences

- A `Geometry` records integer balls, including the zero ball. `Kernel` extends probabilities by zero off a class. For the pointwise theorems use `Results.listed` with a Borel class enumeration, or `Results.theoremC` with a geometry. The [enumeration theorem](../../occasional-bounds/lean/OccasionalBounds/EnumerationAll.lean) supplies the listing from the Borel graph and countable classes. The graph statements need no listing hypothesis.
- Stage n in the increasing ball theorem uses radius n+1 and error 2 to the power −(n+1). The finite envelope for each stage holds for every outcome. The almost sure statements fix a component or a pair first.
- The `RaceInput` route and the `Fixed.Rounding` route remain conditional as separate derivations. The main theorems use the ticket construction instead. Equation (4) now records the ticket estimate. No exponential formula is used.
- `Fixed.opt` uses the infimum of nonnegative feasible bounds. A finite partition law can use an ambient random setoid whose tests are restricted to the finite subset. Diameter and row constraints use the ambient balls.
- The example uses [Paper 10’s Bernoulli shift](../../measurable-matchings/lean/Paper10/Bernoulli.lean) and its [forest theorem](../../measurable-matchings/lean/Paper10/FreeForest.lean).
- [Audit](RandomFinitePartitions/Audit.lean) lists axiom checks and tests the boundary at zero.
- The common ticket order may include unused identifiers. Its index is a permutation, so it is a uniform finite list with possible repetitions. No assertion about attainment by a uniform list is needed. The compact row proof uses a product cube with closed coordinate constraints, whose relevant coordinates on a finite problem give the finite simplices. Diameter restrictions apply on the tested subset. Any partition there extends by singleton classes outside it.
- Section 2 uses a product source for the tower. The separate finite-envelope result can reuse a single seed, since the geometric tail estimate is a union bound. In the approximation argument, changing the value at the endpoint 1 costs zero measure. The dyadic convention still defines a choice there.
- In §3 the two applications of the auxiliary partition estimate can be instantiated separately with the same error bound. Feasibility at support radius zero implies feasibility at radius one. In §4 `UniformBalls` is proved for the chosen metric even though the general waiting-time estimates require only finite individual balls.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build RandomFinitePartitions
lake env lean --run ../../../tools/check_lean_imports.lean RandomFinitePartitions
lake env lean --run ../../../tools/check_lean.lean RandomFinitePartitions OccasionalBounds Paper1 Paper10
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
