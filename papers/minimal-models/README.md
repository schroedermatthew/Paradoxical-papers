# Free Minimal Cantor Models of a Single Borel Action

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Minimal-models.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

For every countable nonamenable group we construct one free Borel action with a minimal Cantor topology for each positive integer and for infinity. The integer is the order of the constant one in the group of continuous integer coinvariants. For an exact group we can make all the actions topologically amenable. Then the integer determines exactly which finite numbers of copies of the space are clopen equidecomposable.

All the topologies agree on a common invariant dense $G_\delta$. We also prescribe how the models fit together. Retaining any set of rows of integer flows gives a model whose period is the greatest common divisor of the row indices. Over a common factor the only continuous equivariant maps between the models are the projections that forget rows. This gives continuum many different extensions even at period one.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
