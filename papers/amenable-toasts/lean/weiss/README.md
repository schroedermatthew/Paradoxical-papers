# RayjunWang's proof, the part that is used here

These 74 files come from [RayjunWang/weiss-problem](https://github.com/RayjunWang/weiss-problem), commit `783879fd5200cac5414be1d744ae9bbae8bfe975` of 31 December 2026. They are under the [Apache License 2.0](LICENSE). That project proves that every Borel action of a countable amenable group is hyperfinite. Its [guide](https://github.com/RayjunWang/weiss-problem/blob/main/README.md) and its [argument](https://github.com/RayjunWang/weiss-problem/blob/main/Prove2Me/argument.md) explain the proof.

We left out the last step of his proof, the files `Weiss/Statement.lean`, `Weiss/End.lean`, `Weiss/Merge.lean` and `Weiss/Main.lean`. The file [Partitions](../AmenableToasts/Partitions.lean) is adapted from `Weiss/End.lean`. We also left out everything that his theorem does not use.

We changed the files in two ways. Every changed file has a note in its first line.

**A weaker hypothesis.** In 11 files a condition on the action takes the place of the amenability of the group. This is `Centers` in `FOne/Base`, and it says that there are finite lists of Borel center maps. RayjunWang's proof uses the amenability of the group only to find such lists. [Elek and Timár](https://github.com/GaborElek/uniform-borel-amenability) noticed this and made the same change in their version of his files. His construction of the lists is still in `FOne/Menu`, with the name `centers_of_amenable`. The other proofs are the same as before. The 11 files are `FOne/Base`, `FOne/Menu`, `FOne/Sweep`, `Weiss/Extension`, `Weiss/Fixed`, `Weiss/Fourth`, `Weiss/Local`, `Weiss/Local/Charts`, `Weiss/Moving`, `Weiss/Vary` and `Weiss/Vary/Sweep`.

**A newer version of Lean.** The original is for Lean 4.33.1. We changed 12 files so that they compile with Lean 4.37.1 and Mathlib v4.37.1. These changes affect no definition and no statement.

| File | Change |
| --- | --- |
| `FOne/Menu`, `FOne/PaletteGraph`, `Weiss/Fourth`, `Weiss/Local/Borel`, `Weiss/Moving` | The lemma `measurable_pi_lambda` has the new name `Measurable.of_eval`. |
| `Weiss/Extension`, `Weiss/Potential` | A set is written out before the proof that it is Borel. |
| `FOne/PatchCost`, `Weiss/Vary/PatchCost` | Some steps are written out. |
| `Weiss/Vary/Stability` | Larger recursion depth for one theorem, and one inequality is proved in two steps. |
| `FOne/Fejer` | A tactic without effect is removed. |
| `Weiss/Fourth/Priority` | One import has a new name. |
