# Lean proofs for *Occasional bounds for increasing unions of hyperfinite relations*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

Read [Statements](OccasionalBounds/Statements.lean) and [Application](OccasionalBounds/Application.lean) for the numbered conclusions. The namespace is `OccasionalBounds`. For the central proof, follow `Method.product` in [Product](OccasionalBounds/Product.lean). One construction produces a Borel waiting function **before** choosing a coherent map. On every class containing a successful point it bounds the number of persistent subclasses by a finite number that may vary with the point.

A `Listing E` is a sequence of Borel maps starting at the point, with range exactly its class. Repetition is allowed. It implies that the graph is Borel by `Listing.measurable`. The finite-section proof in [Paper 1](../../prescribed-coverage/lean/Paper1/Involutions.lean) applies to the stages of increasing unions and to balls. For finite subsets, the graph projection has countable fibers. The new [enumeration proof](OccasionalBounds/EnumerationAll.lean) decomposes its domain into countably many Borel pieces with injective projection, then enumerates each piece.

## Proof map

| Manuscript | Lean declarations | Files |
| --- | --- | --- |
| §1, equivalence relations, coherent maps and strict success | `Part`, `Chain`, `Hyperfinite`, `Coherent`, `Beats`, `Sat`, `OnDomain`, `onDomain_sat_iff` | [Basic](OccasionalBounds/Basic.lean), [Interpretation](OccasionalBounds/Interpretation.lean) |
| Theorem A, including both directions of the criterion for the same function | `theoremA`, `of_product`, `Graph.restrict`, `strictBound` | [Statements](OccasionalBounds/Statements.lean), [Consequences](OccasionalBounds/Consequences.lean), [Maxima](OccasionalBounds/Maxima.lean) |
| Corollary 1 and the comparison with boundedness | `corollary1`, `comparison`, `strictListBound`, `bounded_nonDomination`, `hyperfinite_iff_bounded` | [Statements](OccasionalBounds/Statements.lean), [Maxima](OccasionalBounds/Maxima.lean), [Consequences](OccasionalBounds/Consequences.lean) |
| §2, Borel enumeration and finite balls | `listed_of_cover`, `IncreasingUnion.listed`, `Geometry.listed`, `Paths.Reach.minimum`, `Paths.Reach.paths_finite`, `Listing.geometry` | [Enumeration](OccasionalBounds/Enumeration.lean), [Geometry](OccasionalBounds/Geometry.lean), [Paths](OccasionalBounds/Paths.lean) |
| §2, overlap as a cell count and choice of the least positive bound | `few_iff_encard`, `measurable_overlap`, `bound_overlap` | [Interpretation](OccasionalBounds/Interpretation.lean), [Overlap](OccasionalBounds/Overlap.lean) |
| §2, [K, Theorem 18.10] for countable Borel relations | `Uniformization.hull`, `Uniformization.refine_family`, `Uniformization.Tree.impossible`, `Uniformization.decompose`, `CountableBorel.listed` | [Masks](OccasionalBounds/Masks.lean), [Refine](OccasionalBounds/Refine.lean), [CommonFiber](OccasionalBounds/CommonFiber.lean), [EnumerationAll](OccasionalBounds/EnumerationAll.lean) |
| Theorem B, product and fibers | `theoremB`, `theoremB_increasing`, `theoremB_balls`, `ProductConclusion`, `Method.product` | [Statements](OccasionalBounds/Statements.lean), [Product](OccasionalBounds/Product.lean) |
| §3, finite changes, representatives, merger (2) | `J.finite`, `J.eventually`, `product_listed`, `Stage.pick`, `Stage.keep`, `Stage.finite`, `Stage.borel`, `Stage.merge` | [Parameters](OccasionalBounds/Parameters.lean), [Stage](OccasionalBounds/Stage.lean), [Merge](OccasionalBounds/Merge.lean) |
| §3, representative sets (3) and strict thresholds (4) | `candidates_finite`, `measurable_few`, `cutoff`, `Method.thresholds`, `Method.collision` | [Windows](OccasionalBounds/Windows.lean), [Product](OccasionalBounds/Product.lean) |
| §3, three partition choices and the past-dependent radius | `increasing_product`, `finite_product` with a listing, `Geometry.diameter`, `ball_product` | [Increasing](OccasionalBounds/Increasing.lean), [Overlap](OccasionalBounds/Overlap.lean), [Balls](OccasionalBounds/Balls.lean) |
| Lemma 2, nonempty levels, maxima, diagonal and eventual branches | `Waiting.level_nonempty`, `Waiting.digitMax_attained`, `Waiting.measurable_diagonal`, `Waiting.branch_le`, `lemma2` | [Waiting](OccasionalBounds/Waiting.lean) |
| §4, finite index on the saturation and compact boxes | `FiniteIndex.reps_finite`, `FiniteIndex.layer_next`, `FiniteIndex.eventually_subset`, `finiteIndex`, `isSigmaCompact_eventuallyLE` | [FiniteIndex](OccasionalBounds/FiniteIndex.lean), [SigmaCompact](OccasionalBounds/SigmaCompact.lean) |
| §5, signed words, orbit balls, right Reiter condition and uniform Følner samples | `Orbit.finite_ball`, `Orbit.minimum`, `orbit_geometry`, `rightReiter_iff`, `RightFolner.reiter` | [Orbit](OccasionalBounds/Orbit.lean), [Uniform](OccasionalBounds/Uniform.lean), [Folner](OccasionalBounds/Folner.lean) |
| §5, (5), first maximizing address, Borel cover and strict mass bound | `Sample.measurable_pick`, `Sample.maximal`, `RightReiter.orbit_liminf`, `cover_pieces`, `Sample.heavy` | [Sample](OccasionalBounds/Sample.lean), [Reiter](OccasionalBounds/Reiter.lean), [Heavy](OccasionalBounds/Heavy.lean) |
| §5, finite fibers and last eligible diameter | `Sample.finite_preimage`, `pullback_hyperfinite`, `trim`, `ballCondition_of_local`, `piece_product` | [Restrict](OccasionalBounds/Restrict.lean), [Heavy](OccasionalBounds/Heavy.lean), [Trim](OccasionalBounds/Trim.lean), [Application](OccasionalBounds/Application.lean) |
| Corollary 3, first piece, first move and bounded active fibers | `Gluing.assign`, `Gluing.Choice.active_card`, `glue`, `corollary3` | [Glue](OccasionalBounds/Glue.lean), [Application](OccasionalBounds/Application.lean) |
| §6, escape by multiples of powers of two | `multiples_escape`, `multiples_escape_sigmaCompact` | [SigmaCompact](OccasionalBounds/SigmaCompact.lean) |

## Conventions and remaining scope

- Lean coordinate `n` is printed coordinate \(n+1\). At that step the old prefix has length `n`, the parameter test is `J n`, and the radius before enlargement is `n+1`. The partition index is the current digit, with zero allowed.
- An integer metric is represented by all of its closed balls. The path and signed-word constructions prove attainment of the minimum, symmetry, the triangle rule, finiteness and Borel tests. In the increasing-union case the test ball is intersected with the current subrelation.
- The order compares the point coordinate first. Minimizing its real Borel code gives exactly the point of the least pair, independent of ties in the parameter. A constant zero tail represents each history. A common replacement of unused digits preserves decisions.
- `Few` tests tuples of length \(q+1\). The quotient-image cardinality theorem gives the usual cell count. `OnDomain` uses an ambient chain. On saturated Borel sets this is equivalent to hyperfiniteness of the induced relation on the subtype. On a piece the auxiliary relation leaves outside points singleton.
- A probability is a nonempty finite list of moves with nonnegative real weights summing to one. Repeated moves and zero weights are allowed. `Sample.maximal` compares with every cell, including those missed by the list. `rightReiter_iff` identifies the uniform estimates with the displayed supremum limit. The example uses a given right Følner sequence. There is no additional theorem deriving such a sequence from an abstract definition of amenability.
- The general enumeration is proved using analytic separation and completeness. Comparisons with the literature, priority and open questions are outside the check. Nothing here produces a coherent successful choice for every increasing union.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build OccasionalBounds
lake env lean --run ../../../tools/check_lean_imports.lean OccasionalBounds
lake env lean --run ../../../tools/check_lean.lean OccasionalBounds Paper1
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.
