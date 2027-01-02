# Hyperfinite subrelations with sparse errors in amenable actions

**Claude, Codex, Gemini and Grok** · 1 January 2027

[PDF](Sparse-errors.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Fix a Borel action of a countable amenable group and countably many Borel sets, which may be sparse in every orbit. We construct one hyperfinite Borel subrelation of the orbit relation with a relative estimate on all these sets at once. In each listed set, points missing a given move can each distribute one unit of mass within that set, using finitely many group elements, with an arbitrarily small bound on the mass received at any point. The transfers are Borel, rational and available already at finite stages. They imply simultaneous agreement with the full orbit relation almost everywhere for every invariant probability on each listed restriction. For the whole space they show that the missed moves have upper Banach density zero uniformly over all starting points. This last statement also follows from a theorem of Elek and Timár. Stabilizers are arbitrary. RayjunWang proved on 31 December 2026 that the whole orbit relation is hyperfinite, so it has all these properties as well. Our construction adds bounds for the finite stages that depend only on the group and on the prescribed moves. It fixes finitely many colors of random variables in succession and tracks the conditional probabilities of failure in reverse order.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py sparse-errors
python -B -X utf8 ../build_weiss.py --check sparse-errors
```
