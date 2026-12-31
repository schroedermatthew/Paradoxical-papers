# Borel determinacy for Paper 2

These files adapt [Sven Manthe’s formalization of Martin’s theorem](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean/tree/42bc874b2357ca7e7573b31854a0d09761e11e41) at commit `42bc874b2357ca7e7573b31854a0d09761e11e41`. The original code is distributed under the [Apache License, Version 2.0](LICENSE). The same license applies to these adaptations. See [Manthe’s account of the proof](https://arxiv.org/abs/2502.03432).

The distribution includes the imports needed for [Borel determinacy](Proof/borel_determinacy.lean). The upstream applications and the example of an undetermined game are omitted. The local [entry point](../BorelDet.lean) imports just the theorem and its dependencies.

The port targets Lean and Mathlib 4.37.1. It updates category morphisms, tree restrictions and inverse limits, subtype coercions, strategy transport, proof tactics and generated simplification lemmas. Some files use Lean’s backward compatibility options for definitional equality. The restriction argument identifies the truncated tree through its levelwise bijections. Unused auxiliary material on cardinal injections and colimits is omitted.

[Martin.lean](../Paper2/Martin.lean) specializes the theorem to the full tree of natural-number moves. It translates a winning strategy into the history convention used in Appendix A. The [audit](../Audit.lean) traverses both libraries from the root import.

