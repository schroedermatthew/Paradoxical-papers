# Random increasing partitions of Borel graphs

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Random-partitions.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

We characterize strict Borel amenability of a bounded-degree Borel graph by increasing random Borel partitions into finite classes. At every vertex the probability that the class at stage $n$ misses part of the ball of radius $n$ is at most $2^{-n}$. The partitions are Borel jointly in the outcome and the vertices. With this convention the result answers the first part of Question 7.2 of Elek and Timár. The proof replaces each possible center by copies indexed by distance, so that only finitely many vertices can use any one copy.

Under strict Borel amenability we also show that requiring Borel probability rows leaves the optimal variation unchanged at every prescribed support radius. An analogous finite optimization formula holds for random partitions of prescribed diameter. For the pointwise version of the question we give a necessary and sufficient condition in terms of a random bound on the convergence times of a single sequence of probability rows.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py random-finite-partitions
python -B -X utf8 ../build_weiss.py --check random-finite-partitions
```
