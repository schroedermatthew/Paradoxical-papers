# Dynamical Comparison in Infinite Dimensions

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Infinite-comparison.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Can finitely many open sets cover a compact space if their translates must fit disjointly inside an arbitrarily small open set? We prove this for minimal topologically amenable actions without invariant probabilities under several hypotheses on a subgroup or a quotient. The results include restricted wreath products in which the lamp group is arbitrary and the group shifting the lamps admits paradoxical towers, and extensions of groups with towers by hypercentral groups or solvable groups of finite Prüfer rank. We also give conditions under which comparison passes up from a factor. For a nonamenable quotient, a uniform bound on repetitions of quotient labels in return covers of arbitrarily small diameter implies that all repetitions can be removed. Two actions on the same infinite-dimensional space separate this property from comparison.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
