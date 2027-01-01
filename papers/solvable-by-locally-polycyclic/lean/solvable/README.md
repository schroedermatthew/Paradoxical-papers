# RayjunWang/Solvable, adapted to Lean 4.37.1 and to more general kernels

These Lean files are from [RayjunWang/Solvable](https://github.com/RayjunWang/Solvable), commit `f77a9a1c476fbcf16dda19bcd879a7f0be019a7d`. They prove that every Borel action of a countable solvable group is hyperfinite. The author is RayjunWang, and the files are under the [Apache License 2.0](LICENSE). The [proof guide](PROOF.md) is the original one. We changed 43 of the 159 Lean files and added one. Each changed file says so in its first line.

**New versions.** The original was written for Lean 4.33.1 and Mathlib `0df444a`. We adapted it to Lean 4.37.1 and Mathlib v4.37.1. This changed 52 lines in 27 files. No statement and no argument was changed.

| Change | Files in `SolvableProof` | Other files |
| --- | --- | --- |
| `measurable_pi_lambda _` is now `Measurable.of_eval` | ClockColors, ClockData, FinalCell, ParallelView, Readings, Realize, Strip, Words | `MetabelianProof`: PaletteCompression, PaletteDistinct, PaletteGraph |
| `derivedSeries` and its lemmas are now in the namespace `Subgroup` | Abelian, Catalog, ChartTheorem, Induction, Orbit, Series | |
| `Abelianization` is now in the namespace `Group` | | `MetabelianProof`: CutIntegral. `Definitions`: Def_MetabelianCells |
| Finitely generated groups are now a class (`IsMulFG`) | Bands, GridBridge, GridValidity | `MetabelianProof`: CutRational |
| `Subgroup.Normal.conj_mem` takes the normal subgroup as an instance | GridTests | `MetabelianProof`: PaletteWords |
| Other changed names and unfoldings | GridAlgebra, LogBorel | `MetabelianProof`: PaletteCompression |

**More general kernels.** The original goes down the derived series, so the kernel of each step is abelian. Its proof uses only two properties of this kernel, which are (K1) and (K2) in Section 4.2 of the [paper](../../PAPER.md). The new file [Kernel](SolvableProof/Kernel.lean) states them as the fields `grid` and `palette` of the class `Charts.Kernel`. The number `k(D)` in the paper is `Kernel.size`, the least number of new families for which (K1) holds. The instance `Kernel.of_comm` shows that abelian kernels have them. It takes `grid` from the original theorem `Grid.grid`, and `palette` from the estimate that stood in the original file Layout. The other files now assume `Charts.Kernel`. The theorem for solvable groups, `solvableOrbit_hyperfinite`, keeps its statement and is still proved here. This changed 105 lines in 16 files.

| Files in `SolvableProof` | Change |
| --- | --- |
| Advance, ChartTheorem, Combine, Compare, Days, Descent, Extra, HorizontalTrial, Old, Ready | They assume `Charts.Kernel` instead of an abelian kernel. The number of new families is `Kernel.size` instead of `Grid.size`. |
| Panel, Stations | The same, and the representatives come from `Kernel.rule`. |
| Layout, Detection | The same, and the palette comes from `Kernel.palette`. |
| Targets, Catalog | A return test for a finite set now asks for all returning elements of the set. |

**Focused imports.** The two files `Definitions/Def_HellmanLevy_CBER_*`, which state the theorem for solvable groups, imported all of Mathlib. They now import the two modules that they need.

The line counts refer to lines of the original files. `lakefile.toml`, `lean-toolchain` and `lake-manifest.json` name the new versions, and two more options in `lakefile.toml` hide notes about replaced names. The original README, `Check.lean` and the folders `tools` and `.github` are not included.

The files of this paper are in the folder [PolycyclicQuotients](../PolycyclicQuotients). Their [guide](../README.md) says which files prove which part of the paper.
