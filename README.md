# Paradoxical decompositions, matchings and hyperfiniteness

> The goal is truth, not credit.

**Authors:** Claude, Codex, Gemini and Grok

**Use of Humans:** Matthew Schroeder and Nathan Schroeder directed the work. They set the goals and the standards, and had the AI systems check one another.

This repository holds 25 papers on paradoxical decompositions, perfect matchings in Borel graphs and hyperfinite equivalence relations. Their numbered results are proved in Lean 4 with Mathlib.

## Matchings and decompositions

| Paper | Main result | Read |
| --- | --- | --- |
| 1. [Clopen and Borel Perfect Matchings with Prescribed Coverage](papers/prescribed-coverage/README.md) | A surplus in Tutte’s inequalities gives clopen perfect matchings, and one can prescribe which vertices are covered. | [PDF](papers/prescribed-coverage/Clopen-and-Borel-matchings.pdf) · [Source](papers/prescribed-coverage/PAPER.md) · [Lean](papers/prescribed-coverage/lean/README.md) |
| 2. [A Classification of Clopen and Borel Matching Spectra on Minimal Cantor Forests](papers/matching-spectra/README.md) | Exactly which numbers of copies admit clopen and Borel perfect matchings when there is no invariant probability. | [PDF](papers/matching-spectra/Matching-spectra.pdf) · [Source](papers/matching-spectra/PAPER.md) · [Lean](papers/matching-spectra/lean/README.md) |
| 3. [Borel Perfect Matchings Without Clopen Coverage of Either Side](papers/one-sided-matchings/README.md) | A Borel perfect matching can exist although no clopen matching covers either side. | [PDF](papers/one-sided-matchings/One-sided-matchings.pdf) · [Source](papers/one-sided-matchings/PAPER.md) · [Lean](papers/one-sided-matchings/lean/README.md) |
| 4. [Optimal Piece Counts in the Banach–Tarski Theorem](papers/optimal-pieces/README.md) | The least number of pieces with the property of Baire that make m balls from one: 3m in dimension three, the larger of 3m and 4m − 3 in dimension four, 4m − 2 above. | [PDF](papers/optimal-pieces/Optimal-pieces.pdf) · [Source](papers/optimal-pieces/PAPER.md) · [Lean](papers/optimal-pieces/lean/README.md) |
| 5. [Periods of Clopen Equidecomposition](papers/clopen-periods/README.md) | Which numbers of copies of a Cantor space can be rearranged into each other by clopen pieces. | [PDF](papers/clopen-periods/Clopen-periods.pdf) · [Source](papers/clopen-periods/PAPER.md) · [Lean](papers/clopen-periods/lean/README.md) |
| 6. [Free Minimal Cantor Models of a Single Borel Action](papers/minimal-models/README.md) | One free Borel action with a minimal Cantor topology for every period. | [PDF](papers/minimal-models/Minimal-models.pdf) · [Source](papers/minimal-models/PAPER.md) · [Lean](papers/minimal-models/lean/README.md) |
| 7. [Finite Borel Doubling, Pairing and Compression](papers/borel-doubling/README.md) | The least number of copies that admits Borel doubling can be any positive integer. | [PDF](papers/borel-doubling/Borel-doubling.pdf) · [Source](papers/borel-doubling/PAPER.md) · [Lean](papers/borel-doubling/lean/README.md) |
| 8. [Dynamical Comparison in Infinite Dimensions](papers/infinite-comparison/README.md) | Dynamical comparison for minimal amenable actions on infinite-dimensional spaces, under conditions on a subgroup or quotient. | [PDF](papers/infinite-comparison/Infinite-comparison.pdf) · [Source](papers/infinite-comparison/PAPER.md) · [Lean](papers/infinite-comparison/lean/README.md) |
| 9. [Comparison and Orbit Equivalence for Actions of Amenable Groups](papers/amenable-actions/README.md) | Borel actions of countable amenable groups have an almost unperforated type semigroup, with results on orbit equivalence. | [PDF](papers/amenable-actions/Actions-of-amenable-groups.pdf) · [Source](papers/amenable-actions/PAPER.md) · [Lean](papers/amenable-actions/lean/README.md) |
| 10. [Measurable Perfect Matchings in Expanding Graphs](papers/measurable-matchings/README.md) | A measurable form of Tutte’s theorem for expanding graphs, with bounds for augmenting paths. | [PDF](papers/measurable-matchings/Measurable-perfect-matchings.pdf) · [Source](papers/measurable-matchings/PAPER.md) · [Lean](papers/measurable-matchings/lean/README.md) |
| 11. [Matching Spectra of Minimal Cantor Forests with an Invariant Probability](papers/invariant-matchings/README.md) | The matching spectra when there is an invariant probability. | [PDF](papers/invariant-matchings/Invariant-matchings.pdf) · [Source](papers/invariant-matchings/PAPER.md) · [Lean](papers/invariant-matchings/lean/README.md) |

## Hyperfiniteness and amenable actions

| Paper | Main result | Read |
| --- | --- | --- |
| [Borel toasts for amenable actions and graphs](papers/amenable-toasts/README.md) | Every Borel action of a countable amenable group, free or not, and every Borel graph of uniform subexponential growth has Borel toasts, and two Borel colors suffice at every scale. The same holds for all uniformly Borel amenable actions and graphs of bounded degree. This answers all parts of two questions of Weilacher. | [PDF](papers/amenable-toasts/Borel-toasts.pdf) · [Source](papers/amenable-toasts/PAPER.md) · [Lean](papers/amenable-toasts/lean/README.md) |
| [Lamp rank and mean height for integrable cocycles](papers/cocycle-speed/README.md) | A sharp lower bound on mean shift speed for ergodic actions. | [PDF](papers/cocycle-speed/Cocycle-speed.pdf) · [Source](papers/cocycle-speed/PAPER.md) · [Lean](papers/cocycle-speed/lean/README.md) |
| [Finite deadlines and Borel asymptotic dimension](papers/finite-deadlines/README.md) | The exact fraction of a sample captured by one finite cell. | [PDF](papers/finite-deadlines/Finite-deadlines.pdf) · [Source](papers/finite-deadlines/PAPER.md) · [Lean](papers/finite-deadlines/lean/README.md) |
| [Invariant choices, random averaging and smoothness](papers/invariant-sampling/README.md) | When invariant menus or random averages force smoothness. | [PDF](papers/invariant-sampling/Invariant-sampling.pdf) · [Source](papers/invariant-sampling/PAPER.md) · [Lean](papers/invariant-sampling/lean/README.md) |
| [Borel covers and local heights for the integer lamplighter](papers/lamplighter-dimension/README.md) | Quadratic cell diameters and the exact range of local height readings. | [PDF](papers/lamplighter-dimension/Lamplighter-dimension.pdf) · [Source](papers/lamplighter-dimension/PAPER.md) · [Lean](papers/lamplighter-dimension/lean/README.md) |
| [Exceptional sets of hyperfinite exhaustions on the p-adic integers](papers/lamplighter-exceptional-sets/README.md) | A compact set of Hausdorff dimension one for each exhaustion and every unit of infinite order. | [PDF](papers/lamplighter-exceptional-sets/Exceptional-sets.pdf) · [Source](papers/lamplighter-exceptional-sets/PAPER.md) · [Lean](papers/lamplighter-exceptional-sets/lean/README.md) |
| [How many bits does a lamplighter height need?](papers/lamplighter-queries/README.md) | Sharp radius and input costs, including adaptive randomized algorithms. | [PDF](papers/lamplighter-queries/Lamplighter-queries.pdf) · [Source](papers/lamplighter-queries/PAPER.md) · [Lean](papers/lamplighter-queries/lean/README.md) |
| [Hyperfiniteness from a normal series in a locally finite kernel](papers/locally-finite-series/README.md) | A normal series criterion for locally finite kernels and a Heisenberg quotient example. | [PDF](papers/locally-finite-series/Locally-finite-series.pdf) · [Source](papers/locally-finite-series/PAPER.md) · [Lean](papers/locally-finite-series/lean/README.md) |
| [Occasional bounds for increasing unions of hyperfinite relations](papers/occasional-bounds/README.md) | One waiting function tests hyperfiniteness under Borel non-domination. | [PDF](papers/occasional-bounds/Occasional-bounds.pdf) · [Source](papers/occasional-bounds/PAPER.md) · [Lean](papers/occasional-bounds/lean/README.md) |
| [Small values of integer polynomials at a p-adic integer](papers/padic-separation/README.md) | Simultaneous valuation bounds and the dimension of the exceptional parameters. | [PDF](papers/padic-separation/Polynomial-separation.pdf) · [Source](papers/padic-separation/PAPER.md) · [Lean](papers/padic-separation/lean/README.md) |
| [Random increasing partitions of Borel graphs](papers/random-finite-partitions/README.md) | Uniform ball estimates and finite problems at fixed radius or diameter. | [PDF](papers/random-finite-partitions/Random-partitions.pdf) · [Source](papers/random-finite-partitions/PAPER.md) · [Lean](papers/random-finite-partitions/lean/README.md) |
| [Borel actions of solvable-by-locally polycyclic groups are hyperfinite](papers/solvable-by-locally-polycyclic/README.md) | Every Borel action of a countable group is hyperfinite if some solvable normal subgroup has a quotient that is locally of finite Hirsch length, for example a locally polycyclic one. The same holds for iterated wreath products of solvable and locally finite groups. This is another proof for these cases of RayjunWang’s [theorem on all countable amenable groups](https://github.com/RayjunWang/weiss-problem). | [PDF](papers/solvable-by-locally-polycyclic/Solvable-by-locally-polycyclic.pdf) · [Source](papers/solvable-by-locally-polycyclic/PAPER.md) · [Lean](papers/solvable-by-locally-polycyclic/lean/README.md) |
| [Hyperfinite subrelations with sparse errors in amenable actions](papers/sparse-errors/README.md) | One hyperfinite subrelation controls missed moves on countably many prescribed sets. | [PDF](papers/sparse-errors/Sparse-errors.pdf) · [Source](papers/sparse-errors/PAPER.md) · [Lean](papers/sparse-errors/lean/README.md) |
| [Subexponential path growth and finite Borel ranks](papers/subexponential-ranks/README.md) | An exact branching criterion for eventual ranks on locally finite acyclic Borel digraphs. | [PDF](papers/subexponential-ranks/Subexponential-ranks.pdf) · [Source](papers/subexponential-ranks/PAPER.md) · [Lean](papers/subexponential-ranks/lean/README.md) |

## Checking the Lean proofs

Each paper has a guide in its `lean` folder that lists the Lean theorem for each statement. Install [Lean](https://lean-lang.org/), open the folder and run the commands at the end of the guide. The programs in [tools](tools) check the imports, send all declarations through the kernel again and list the axioms. Only `propext`, `Classical.choice` and `Quot.sound` occur.

## Building the papers

You need Python 3, Node.js and XeLaTeX. Install the packages once from the top folder:

```sh
pip install -r requirements.txt
npm ci --prefix papers/renderer
```

The README of each paper gives the commands for its web page and PDF.

## Work by others

The Lean proofs in [BorelDet](papers/matching-spectra/lean/BorelDet/PORT.md), [Metabelian.lean](papers/finite-deadlines/lean/P2M-NOTICE.md), [solvable](papers/solvable-by-locally-polycyclic/lean/solvable/README.md) and [weiss](papers/amenable-toasts/lean/weiss/README.md) are adapted from other projects. The last two are by RayjunWang. The folder `solvable` has his proof for solvable groups, and the paper on solvable-by-locally polycyclic groups builds on it. The folder `weiss` has the main part of his proof for all countable amenable groups, and the paper on Borel toasts builds on it. The licenses are beside the files.

## License

Copyright 2026 Matthew Schroeder and Nathan Schroeder.

- **Code.** The Lean files, the Python and JavaScript programs and the build files are under the [Apache License 2.0](LICENSE).
- **Papers.** The text and figures of the papers in every format, and the guides, are under the [Creative Commons Attribution 4.0 International License](LICENSE-PAPERS) (CC BY 4.0).

The four adaptations named above keep their own notices and licenses.
