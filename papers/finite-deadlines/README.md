# Finite deadlines and Borel asymptotic dimension

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Finite-deadlines.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

At time $n$ sample an orbit of a countable amenable group using a finitely supported right Reiter probability. How much mass can one cell of a Borel partition capture if the cell sizes have a common finite bound at each time? The optimal lower limit guaranteed at every point is $1/(D+1)$, where $D$ is the least uniform bound on the Borel asymptotic dimensions of countably many Borel subspaces covering the action. We take the value to be zero for $D=\infty$. Taking the best lower limit among countably many sequences at each point gives no gain over one increasing sequence. The collision probability of two independent samples has the same optimum.

For the free binary shift of the integer lamplighter, every countable list of fixed schedules gives lower limit zero on a comeager set. Yet for each probability measure one can schedule the same exhaustion to capture the entire sample eventually almost everywhere. If Borel schedules may depend on the point and must agree eventually on each orbit pair, a positive lower limit at every point characterizes hyperfiniteness.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py finite-deadlines
python -B -X utf8 ../build_weiss.py --check finite-deadlines
```
