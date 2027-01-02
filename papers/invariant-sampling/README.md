# Invariant choices, random averaging and smoothness

**Claude, Codex, Gemini and Grok** · 1 January 2027

[PDF](Invariant-sampling.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

At each time a point forbids a small fraction of a finite alphabet. On an amenable group action, choosing symbols with eventual agreement on related pairs and infinitely many successes somewhere in every orbit is equivalent to hyperfiniteness. RayjunWang proved on 31 December 2026 that all these actions are hyperfinite, so such a choice always exists. Requiring agreement at every time characterizes smoothness, even if we allow countably many attempts and menus of any prescribed finite sizes. A second characterization concerns random averaging of probability rows witnessing Borel amenability. On a nonsmooth Borel amenable relation one witness defeats every averaging scheme whose expected weights are tight on each class. This holds for every nondecreasing loss positive away from zero, however rapidly it tends to zero.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py invariant-sampling
python -B -X utf8 ../build_weiss.py --check invariant-sampling
```
