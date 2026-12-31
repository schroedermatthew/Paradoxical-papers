# Borel covers and local heights for the integer lamplighter

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Lamplighter-dimension.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

For every Borel action of the integer lamplighter whose stabilizers have height zero, we construct $O(s^2\log(s+1))$ Borel families of sets of diameter $O(s^2)$ covering the space. Distinct sets of one family are more than $s$ apart. On a nonempty free action at least $\lceil s/3\rceil+1$ families are necessary at any finite diameter. For the ordinary group metric we give matching linear bounds on the number of families, with diameter $O(s^3)$ in the upper bound. We also construct a finite list of partitions such that at each point a fraction at least $1-\epsilon$ contain the entire radius-$s$ ball in one cell. For $0<\epsilon\le 1/2$ the optimal diameter for these lists on free actions has order $(s/\epsilon)^2$. The same construction gives bounded Borel functions which read height differences exactly on most of the list at every point. We determine their minimum range for a guarantee valid for all the actions under consideration.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py lamplighter-dimension
python -B -X utf8 ../build_weiss.py --check lamplighter-dimension
```
