# Lean proofs for *Subexponential path growth and finite Borel ranks*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

Names are in `SubexponentialRanks`. Several rows abbreviate a shared namespace after the first name.

| Paper | Lean result | Scope |
| --- | --- | --- |
| §1, example | [Audit](SubexponentialRanks/Audit.lean) · `Audit.example_ranks, example_test, no_fixed` | The successor graph admits ranks but no single finite-range rank increases on every edge. |
| §§1–2 | [Paths](SubexponentialRanks/Paths.lean) · `LocallyFinite, Ranks, Unbounded, search, long_borel, ray_of_long` | Finite-section Borel search, finite paths, and extraction of an infinite path. |
| §1.1 | [Moves](SubexponentialRanks/Moves.lean) · `component, domain_borel, common_deadline` | One countable component contains only Borel subsets. At each vertex one deadline covers all outgoing edges. |
| §1.1, (2) | [Growth](SubexponentialRanks/Growth.lean) · `prefixes, prefixes_finite, Slow, Pass, InOneComponent, Tests` | Distinct finite vertex sequences admitting infinite continuations, with the domain and cap fixed. |
| Theorem A | [Main](SubexponentialRanks/Main.lean), [Criterion](SubexponentialRanks/Criterion.lean), [Growth](SubexponentialRanks/Growth.lean) · `theoremA, theoremA_ca, theoremA_forward, theoremA_bc` | All three equivalences. The proof of (c) → (a) constructs the ordered pieces from the list alone. |
| §1.1, consequences | [Statements](SubexponentialRanks/Statements.lean), [Witness](SubexponentialRanks/Witness.lean), [Main](SubexponentialRanks/Main.lean) · `all_paths, Removal.exponential, common_witness` | The bound using all forward paths suffices. Failure gives a single subset for all tasks and a rational exponential base for each point and task. |
| Lemma 1 | [Criterion](SubexponentialRanks/Criterion.lean), [Costs](SubexponentialRanks/Costs.lean) · `deadline, cost_of_ranks, lemma1, height_iff, cut, quadratic, ranks_of_cost` | Both directions on the chosen domain. The range at time n lies between −n(n+1) and zero. |
| Lemma 2 | [OrbitBounds](SubexponentialRanks/OrbitBounds.lean), [Coloring](SubexponentialRanks/Coloring.lean), [Centers](SubexponentialRanks/Centers.lean), [Sparse](SubexponentialRanks/Sparse.lean) · `Orbit.powers, coloring, Orbit.centers, Orbit.lemma2` | The degree estimate, Borel coloring, local minima by descent and the last eligible point. The hitting bound is 2rL and the count in n consecutive vertices is at most n/L+2. |
| §§1.2, 3.1 | [Branches](SubexponentialRanks/Branches.lean), [NeighborSums](SubexponentialRanks/NeighborSums.lean), [Selection](SubexponentialRanks/Selection.lean) · `Branch.measurable_live, Branch.more, Branch.counts, measurable_sum, Branch.select` | Borel continuation domain, exact successor recursion, duplicate-free summation and a Borel maximizing successor. |
| §3.1, (4) | [Parameters](SubexponentialRanks/Parameters.lean), [LocalStage](SubexponentialRanks/LocalStage.lean) · `Marking.parameters, adjust, make_stage` | Raise the cost by taking a maximum with incoming degree. Choose the scales, bound predictor fibers, construct a Borel predictor and marks. |
| §3.1, (5) | [Predict](SubexponentialRanks/Predict.lean) · `converges, recursion, edge_cost, mistakes` | Convergence of the weighted series, its recursion, the single-step inequality and the mistake estimate for s edges. |
| §§3.2–4, (6) | [Entrance](SubexponentialRanks/Entrance.lean), [Tags](SubexponentialRanks/Tags.lean) · `Marking.entrance, tags` | Least positive entrance budget, recursive marking and the unique positive tags. |
| §4, (8) | [Potential](SubexponentialRanks/Potential.lean), [Segment](SubexponentialRanks/Segment.lean) · `Marking.potential, windows, missed_bound, segment` | The excess along a predictor run lies between zero and two. Telescoping gives (8). Every missed visit witnesses a failure among the next J edges. |
| §4, (7) | [Marks](SubexponentialRanks/Marks.lean) · `Marking.starting, change, available, hit, unbounded` | Borel nonnegative starting allowances, availability induction, contradiction on a bounded path and the final maximum cost. |
| Proposition 3 | [OneTest](SubexponentialRanks/OneTest.lean), [Tasks](SubexponentialRanks/Tasks.lean) · `marking_data, proposition3, proposition3_domain` | Constructs the inputs of the marking argument. Gives an unbounded cost and eventual ranks on a Borel domain. |
| Lemma 4, (9) | [Positive](SubexponentialRanks/Positive.lean), [Statements](SubexponentialRanks/Statements.lean) · `Removal.success, bad_mono, test_edge, measurable_pass, lemma4` | Failure at a positive rate, restriction and propagation along the chosen direction, and the Borel success test. |
| Lemma 5 | [Fusion](SubexponentialRanks/Fusion.lean), [Statements](SubexponentialRanks/Statements.lean) · `Removal.Progress, Model, uniform, step, fuse, bounded, lemma5` | Refine the topology for all answer bits. Choose finite answers and fix one Baire coordinate per step, preserving witnesses at all countable stages. |
| §5.2, tree bound | [TreeBound](SubexponentialRanks/TreeBound.lean) · `Removal.high_step, tree_bound` | In a Borel family of rooted trees on a countable alphabet the root ranks have a common strict countable bound if all roots are well founded. |
| §5.2, names | [Names](SubexponentialRanks/Names.lean) · `Removal.names, code, realize` | A Borel enumeration of the component allows different names for a point. Paths of live points are exactly the extendible prefixes. |
| §5.2, requests | [Obligations](SubexponentialRanks/Obligations.lean) · `Removal.answers, rule, measurable_rule, holds, list_answers` | Each answer test uses only Borel data. Distinctness is checked on the decoded vertices. |
| Lemma 6, (10) | [Stages](SubexponentialRanks/Stages.lean), [Extinction](SubexponentialRanks/Extinction.lean), [Statements](SubexponentialRanks/Statements.lean) · `Removal.K, criterion, stage_borel, enough, actual, fails, extinction, lemma6` | The decreasing domains are Borel at every countable stage. A persistent family gives actual continuations and failures in a common subset, contradicting (c). |
| §5.3 | [Stages](SubexponentialRanks/Stages.lean), [Layers](SubexponentialRanks/Layers.lean), [Tasks](SubexponentialRanks/Tasks.lean), [Gluing](SubexponentialRanks/Gluing.lean) · `Removal.strata, layers, tasks, glue, reverse_rank` | First successful stage, preferred sign, least successful index, local ranks and placement in successive integer intervals. |
| Lemma 7, (11) | [Balanced](SubexponentialRanks/Balanced.lean) · `crossing, balance, jump, lemma7` | Balanced level and symmetric differences for two probability-preserving maps and any measurable integer function. |
| Lemma 8, (12) | [Weights](SubexponentialRanks/Weights.lean), [ShiftGap](SubexponentialRanks/ShiftGap.lean) · `Shift.young, sum_w, sharp, energy, full_gap, lemma8` | Weighted tree inequality with constant 2√3, Fourier comparison using Paper 10 and the exact interval-shift estimate. |
| Lemma 8, both free parts | [BinaryGap](SubexponentialRanks/BinaryGap.lean), [FreeBits](SubexponentialRanks/FreeBits.lean), [FreeAction](SubexponentialRanks/FreeAction.lean), [Gap](SubexponentialRanks/Gap.lean), [Statements](SubexponentialRanks/Statements.lean) · `Shift.Binary.fair, projection, conull, binary_gap, quantitative, level_bound, lemma8` | The inversion and threshold factor, conull freeness by disjoint pairs, and the strict bound δ > 1/30 for both actions. |
| §6.3, (3) | [Count](SubexponentialRanks/Count.lean), [Subdivision](SubexponentialRanks/Subdivision.lean), [Gap](SubexponentialRanks/Gap.lean) · `equation3, Subdivision.test, incoming, outgoing, acyclic, counts, path_gain, failure_small, no_ranks_subdivision` | Counts all paths in both directions. A path of K edges forces an eventual increase of at least K. Decreasing tails give the measure contradiction. |
| Theorem B | [Sharpness](SubexponentialRanks/Sharpness.lean), [Rates](SubexponentialRanks/Rates.lean), [TwoLevels](SubexponentialRanks/TwoLevels.lean), [Statements](SubexponentialRanks/Statements.lean) · `Shift.no_cycle, Shift.theoremB, theoremB, segment_bound, rate, Shift.sharpness` | The interval shift gives the graph for each K > 0 and rules out every fixed positive rate. |
| §7.1 | [Moves](SubexponentialRanks/Moves.lean) · `Moves.positive, orbit, graph, ranks` | Two height-one moves, vertex stabilizers of height zero, degree at most two, component and orbit comparison and the two inequalities. |
| Corollary 9 | [Growth](SubexponentialRanks/Growth.lean), [FirstMove](SubexponentialRanks/FirstMove.lean), [Main](SubexponentialRanks/Main.lean) · `pass_of_unique, slow_shift, pass_after_edge, corollary9_tests, corollary9` | Uniqueness of internal rays or prepending a successful first edge. The conclusion permits at most one exceptional outgoing edge per vertex. |
| Proposition 10 | [Criterion](SubexponentialRanks/Criterion.lean), [Sharpness](SubexponentialRanks/Sharpness.lean), [TwoLevels](SubexponentialRanks/TwoLevels.lean), [Statements](SubexponentialRanks/Statements.lean) · `proposition10_forward, Shift.base_obstruction, Shift.cross_local, Shift.proposition10_counterexample, hyperfinite_cover, proposition10` | Finite Borel equivalences covering the edges suffice. Even such a cover fails on the ranked two-level graph. |

## Conventions and dependencies

- `LocallyFinite` asks that the relation be Borel and its outgoing sections finite. Use `flip` for the incoming sections. The induced graph keeps outside vertices isolated. The ambient space can also be the Borel subtype itself.
- `Slow` expresses the zero upper limit by convergence to zero of the nonnegative normalized logarithms. The value at length zero is irrelevant. Length counts edges, except that the height argument in Lemma 1 explicitly counts vertices. `walks` includes finite paths without infinite continuations.
- Nonempty countable lists allow repetitions and use indices in ℕ. `Stage R w i` has cap i+1. The availability estimate is applied to initial segments of bounded rays. The budget (6) is encoded by its least integer upper bound.
- The direct recursion (10) tests every earlier stage. Formula (9) propagates the successful test at the point’s first removal. The generic interface `Layers` calls these tests `f`. Existence of the data is proved in `Removal.strata`. Ordinals below a countable bound are transferred to an order-isomorphic small type.
- `Removal.rule` allows length zero in the growth search. Its normalized logarithm then vanishes, so it cannot meet the strictly positive threshold. Repeated names can never increase a count. `Removal.tree_bound` uses the child relation on a countable set of possible nodes, with well-foundedness at the root.
- `Bool` indexes the two generators and the two directions. The subdivision uses a triple with unused points isolated, as in the text. `Covered` permits finite Borel equivalences larger than the component relation. `hyperfinite_cover` passes from an actual exhaustion to this version.
- [Paper 1](../../prescribed-coverage/lean/Paper1/Involutions.lean) proves finite-section enumeration. Mathlib provides Polish refinement and continuous parametrization by Baire space. [Paper 10](../../measurable-matchings/lean/Paper10/Bernoulli.lean) supplies the interval shift and the Fourier comparison, including [finite stabilizers](../../measurable-matchings/lean/Paper10/TorusShift.lean). They are included in the combined replay.
- The two-move result works for any group with the stated heights. The lamplighter notation motivates the hypotheses. The reference to metabelian hyperfiniteness in §7.2 is background. None of these proofs invokes that theorem. Bibliographic and historical descriptions in §8 are outside the formal statements.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build SubexponentialRanks
lake env lean --run ../../../tools/check_lean_imports.lean SubexponentialRanks
lake env lean --run ../../../tools/check_lean.lean SubexponentialRanks Paper1 Paper10
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
