# Subexponential path growth and finite Borel ranks

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Subexponential-ranks.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Let a Borel directed graph have no directed cycles and finitely many incoming and outgoing edges at each vertex. We characterize when there is a sequence of finite-range Borel integer functions eventually increasing strictly across each edge. Such ranks exist exactly when there is a countable list of Borel costs with the following property. Every nonempty subset of a component contains a vertex where, for one listed cost and one direction, the number of path prefixes extendible forever inside the subset under a cost bound grows subexponentially. The same vertex, cost and direction must work for every bound. The growth rate can vary from point to point.

The proof predicts the next vertex from a weighted count of continuations. Sparse sets of markers catch all paths on which the prediction makes sufficiently few errors. To let the successful test vary we repeatedly remove every vertex passing some test. We prove that this process ends at a countable stage by making finitely many choices at a time, preserving the possibility of continuing to arbitrarily late stages. Subdivisions of the free-group shift show that no fixed positive exponential rate suffices, even with at most two incoming and two outgoing edges.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py subexponential-ranks
python -B -X utf8 ../build_weiss.py --check subexponential-ranks
```
