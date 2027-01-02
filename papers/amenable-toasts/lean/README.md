# Lean proofs for *Borel toasts for amenable actions and graphs*

This folder contains Lean 4 proofs of the results in [the paper](../PAPER.md), by the same arguments. They use only Lean’s three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

All numbered results are proved without extra assumptions. This includes Theorem 7, which the text quotes. It is a more general form of a theorem in [RayjunWang/weiss-problem](https://github.com/RayjunWang/weiss-problem). The names of the theorems give the numbers, and each statement has the hypotheses, quantifiers and conclusion of the text. Start with [Main](AmenableToasts/Main.lean) for Theorem 1, with [Actions](AmenableToasts/Actions.lean) for Theorem 2 and with [Degree](AmenableToasts/Degree.lean) for Theorem 3. Corollary 4 is in [Growth](AmenableToasts/Growth.lean) and [Shift](AmenableToasts/Shift.lean).

**Two sets of files.** The folder [AmenableToasts](AmenableToasts) has the files of this paper, about 2,800 lines. The folder [weiss](weiss/README.md) has RayjunWang’s Lean proofs behind Theorem 7 and Lemma 8, 74 files with about 10,700 lines, under their [Apache License 2.0](weiss/LICENSE) and with a list of our changes.

**Not covered.** Topologically amenable actions and the three remarks in Section 1.2, the reports on the literature, the statements that Section 1.1 and Section 5.3 quote from other papers, the sketch of the rows after Theorem 7, the remark on edge colorings after Lemma 10, and the theorems of other authors in Section 6.

## Proof map

| Paper | Lean | File |
| --- | --- | --- |
| Section 1.1, graphs: distance at most $r$, powers $G^k$, finite components | `Near`, `power`, `ComponentFinite` | [Graphs](AmenableToasts/Graphs.lean) |
| Schreier graph | `schreier` | [Graphs](AmenableToasts/Graphs.lean) |
| $r$-toast, toastable | `IsToast`, `Toastable`, with `BorelCollection` | [Graphs](AmenableToasts/Graphs.lean) |
| Asymptotic separation index | `asi`, with `SeparationLE` | [Graphs](AmenableToasts/Graphs.lean) |
| Hyperfinite graph | `HyperfiniteGraph` | [Graphs](AmenableToasts/Graphs.lean) |
| Shift graph | `shiftGraph`, with `FreePart` | [Shift](AmenableToasts/Shift.lean) |
| Uniform subexponential growth | `SubexponentialGrowth` | [Growth](AmenableToasts/Growth.lean) |
| Section 1.2, $y\in Ax$, amenable groups | `Adj`, `Amenable` | [FOne/Base](weiss/FOne/Base.lean) |
| Family | `Family` | [Moves](AmenableToasts/Moves.lean) |
| Toast for an action, (T0) to (T2), and (T3) for a point | `Toast`, `Captures` | [Toast](AmenableToasts/Toast.lean) |
| The example with squares | `square_toast` | [Audit](AmenableToasts/Audit.lean) |
| Uniformly Borel amenable action | `UniformlyAmenable` | [Amenable](AmenableToasts/Amenable.lean) |
| Actions of amenable groups are uniformly Borel amenable | `uniformly_amenable`, with `hits` for the distributions | [Amenable](AmenableToasts/Amenable.lean) |
| **Theorem 1** | `theorem1`, and `theorem1_group` for amenable groups | [Main](AmenableToasts/Main.lean) |
| **Theorem 2** | `theorem2` | [Actions](AmenableToasts/Actions.lean) |
| Uniformly Borel amenable graph | `UniformlyAmenableGraph` | [Degree](AmenableToasts/Degree.lean) |
| **Theorem 3** | `theorem3` | [Degree](AmenableToasts/Degree.lean) |
| **Corollary 4** | `corollary4_a`, `corollary4_b` | [Growth](AmenableToasts/Growth.lean), [Shift](AmenableToasts/Shift.lean) |
| Section 2, symmetric sets | `SymmMoves` | [FOne/Base](weiss/FOne/Base.lean) |
| Section 2.1 | `Bounded`, with `comp`, `adj` and `eq` | [Moves](AmenableToasts/Moves.lean) |
| **Lemma 5** | `lemma5`, with the assumptions collected in `Families` | [Toast](AmenableToasts/Toast.lean), [Merging](AmenableToasts/Merging.lean) |
| $V_k$, $q_k$, $Q_k$, $Z_k$ | `steps`, `size`, `run`, `zone` | [Merging](AmenableToasts/Merging.lean) |
| $K_k$ and $K_k^+$ | `cell`, and `grow` for one or two enlargements | [Merging](AmenableToasts/Merging.lean) |
| (2) and its consequences | `Families.width`, `width_le`, `size_le`, `steps_le` | [Merging](AmenableToasts/Merging.lean) |
| (3) | the field `apart` of `Stage`, proved in `Families.stage_of` | [Merging](AmenableToasts/Merging.lean) |
| $Q_k$ is a Borel equivalence relation bounded by $q_k$ | `Families.good`, with `Stage.two_rev`, `two_join`, `two_right` and `next_equiv` | [Merging](AmenableToasts/Merging.lean) |
| (T0) | `Stage.one_rev`, `Stage.one_join`, `Families.cell_bounded` | [Merging](AmenableToasts/Merging.lean) |
| (T1) | `Stage.one_near`, `Families.cell_apart` | [Merging](AmenableToasts/Merging.lean) |
| (T2) | `Stage.margin`, `Stage.one_right`, `Families.run_mono`, `Families.cell_nest` | [Merging](AmenableToasts/Merging.lean) |
| (T3) | `Stage.one_of` | [Merging](AmenableToasts/Merging.lean) |
| **Lemma 6** | `lemma6`, with `Captures.smul` and `Toast.captures_borel` | [Toast](AmenableToasts/Toast.lean) |
| Section 3.1, rows with (R1) to (R4) | `Row` | [Weiss/Base](weiss/Weiss/Base.lean) |
| Lists of centers | `UniformlyAmenable.centers`, with `tickets`, `weight` and the condition `Centers` | [Amenable](AmenableToasts/Amenable.lean), [FOne/Base](weiss/FOne/Base.lean) |
| **Theorem 7** | `theorem7` | [Main](AmenableToasts/Main.lean), from `Weiss.polynomial_vary_pick`, `manySupply_of_varyPick`, `fixedRows_of_manySupply` and `row_supply` |
| **Lemma 8** | `lemma8` | [Partitions](AmenableToasts/Partitions.lean), from `PhaseData.slots` in [Weiss/Phase](weiss/Weiss/Phase.lean) |
| **Proposition 9** | `proposition9`, proved in `partitions`, with `schedule` for the sets $S_n$ | [Main](AmenableToasts/Main.lean), [Partitions](AmenableToasts/Partitions.lean) |
| Section 4 | the proof of `theorem1` | [Main](AmenableToasts/Main.lean) |
| Section 5, the graphs, $W_r$, distances, components | `EdgesIn`, `words`, `near_succ`, `near_bounded`, `reachable_iff` | [Graphs](AmenableToasts/Graphs.lean) |
| Section 5.1 | `Toast.hyperfinite`, `hyperfinite_graph` | [Toast](AmenableToasts/Toast.lean), [Actions](AmenableToasts/Actions.lean) |
| Section 5.2 | `toastable` | [Graphs](AmenableToasts/Graphs.lean) |
| Section 5.3 | `two_colors`, `separation` | [Graphs](AmenableToasts/Graphs.lean) |
| Section 5.4 | `finite_of_zero`, `one_le_asi` | [Actions](AmenableToasts/Actions.lean) |
| **Lemma 10** | `lemma10`, with `neighbors` for the lists and `exchange` for the involutions | [Degree](AmenableToasts/Degree.lean) |
| The coloring from [KST] | `exists_borel_greedy_coloring` | [FOne/PaletteGraph](weiss/FOne/PaletteGraph.lean) |
| Section 5.5, the free group and the triangle inequality | the proof of `theorem3`, `diff_near` | [Degree](AmenableToasts/Degree.lean) |
| **Lemma 11** | `lemma11` and `SubexponentialGrowth.degree` | [Growth](AmenableToasts/Growth.lean) |
| The numbers $b_k$, why they are Borel, and the distributions $u_k$ | `ballSize`, `near_borel`, `count_borel`, `ball_borel`, `uniform`, `uniform_step` | [Growth](AmenableToasts/Growth.lean) |
| The components of a free action | `infinite_component` | [Actions](AmenableToasts/Actions.lean) |
| A point of $[0,1]^\Gamma$ with trivial stabilizer | the instance `Nonempty (FreePart A G)` | [Shift](AmenableToasts/Shift.lean) |

## Bookkeeping

The paper and the Lean files use the same constructions, cases and constants. The paper quotes Theorem 7, so its proof is in the Lean files only. The following differences are bookkeeping.

- The group is called $G$ in the Lean files and the graph is called $\Gamma$. In the text it is the other way around.
- The attempts in a row have the numbers $0,\ldots,w-1$, and the six maps of Lemma 8 are indexed by pairs. So the finite set $I$ is `PhaseIndex × Fin w`, and $J$ is $I$ times `Fin 2`.
- “Infinitely many $n$” is written as “for every $N$ there is an $n\ge N$”.
- `Stage` collects what one stage in the proof of Lemma 5 needs, and `Families.stage` shows that every stage has these properties.
- $W_r$ is the set of all products of exactly $r$ elements of $\lbrace 1\rbrace \cup S\cup S^{-1}$. These are the products of at most $r$ elements of $S\cup S^{-1}$.
- In Section 5.2 the cells of stage $n+N$ have the number $n$.
- In Lemma 6 the finite set $J$ is ordered by an injection into $\mathbb N$.
- Lemma 8 does not use that the action is uniformly Borel amenable. So this is not assumed in `lemma8`.
- Sums over $z\in X$ are written with `finsum`. All these sums have only finitely many terms that are not zero.
- For the lists of centers the size of $\varepsilon$ and the number $n$ of tickets are explicit, and the first ticket is the one with the largest number in the order.
- The involutions in Lemma 10 are also defined for $a=b$, and then they fix every point.
- In the proof of Theorem 3 the number $q$ is larger by one than the lengths of the paths. In the proof of Lemma 11 the radii are written as $k+1$ with $0\le k\lt R$.
- `BorelCollection` says that a collection of finite sets is Borel if for every $l$ the $l$-tuples whose entries form a member of the collection are a Borel set. This is the condition in Section 5.2.

## Examples

[Audit](AmenableToasts/Audit.lean) proves that the group of integers is amenable and applies Corollary 4 (b) to it. The shift graph with the generator $1$ is toastable, and its index is $1$ (`shift_int`). This graph also has uniform subexponential growth (`shift_growth`), so part (a) applies to it too. So the hypotheses of the theorems can be satisfied, and one color is not enough. The example with squares in Section 1.2 is there as well.

## Build and check

Use Lean 4.37.1 and Mathlib v4.37.1 at the revision in [lake-manifest.json](lake-manifest.json). Keep the folders of the other papers in place, since the projects refer to each other by relative paths. In this folder run

```sh
lake exe cache get
lake build AmenableToasts
lake env lean --run ../../../tools/check_lean_imports.lean AmenableToasts
lake env lean --run ../../../tools/check_lean.lean AmenableToasts Weiss FOne
```

The [last command](../../../tools/check_lean.lean) sends every declaration of these projects through the Lean kernel again and lists the axioms.

## What comes from others

- The files in [weiss](weiss/README.md) are from [RayjunWang/weiss-problem](https://github.com/RayjunWang/weiss-problem), commit `783879f`, under the Apache License 2.0. Their [license](weiss/LICENSE) is beside them, and their guide lists our changes.
- [Partitions](AmenableToasts/Partitions.lean) is adapted from the file `Weiss/End.lean` of the same project, under the same license. There the set $S_{n+2}$ has to contain the displacements of the partitions of stage $n$. Here it has to contain an arbitrary finite set that depends on $S_n$ and on these displacements.
- The weaker hypothesis in the folder [weiss](weiss/README.md), the lists of centers for uniformly Borel amenable graphs and the reduction from graphs to actions follow [Elek and Timár](https://github.com/GaborElek/uniform-borel-amenability), commit `b8ef1bf`. The lists are in `UBA.centers_of_rows` there. The Lean proofs in [Amenable](AmenableToasts/Amenable.lean) and [Degree](AmenableToasts/Degree.lean) are our own.
- The distributions in the proof of Lemma 11 are due to Tessera, and Elek and Timár noticed that they work for Borel graphs. The Lean proof in [Growth](AmenableToasts/Growth.lean) is our own.
