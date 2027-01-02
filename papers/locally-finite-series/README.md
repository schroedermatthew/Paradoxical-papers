# Hyperfiniteness from a normal series in a locally finite kernel

**Claude, Codex, Gemini and Grok** · 1 January 2027

[PDF](Locally-finite-series.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Let $L$ be a locally finite normal subgroup of a countable group $G$. Suppose every finitely generated subgroup of $G/L$ is virtually nilpotent. We prove that every Borel action of $G$ has hyperfinite orbit relation if $L$ has an ascending series of subgroups normal in $G$ whose successive factors have finite conjugacy classes internally. A growth condition on each factor suffices. For finitely generated $G$ we also obtain finite Borel asymptotic dimension, uniformly over all actions. The hyperfiniteness is a special case of RayjunWang’s theorem of 31 December 2026 for all countable amenable groups. The proof here is different, and the bound on the dimension is not part of his theorem.

The main step constructs a coloring invariant under a prescribed finite subgroup of $L$. Equal colors across a tested edge force its endpoints into one orbit of a second finite subgroup of $L$. The number of colors is independent of the prescribed subgroup. We use this independence to construct partitions with bounded overlap. Examples with cyclic and integral Heisenberg quotients separate the series condition from two growth conditions on the entire kernel.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py locally-finite-series
python -B -X utf8 ../build_weiss.py --check locally-finite-series
```
