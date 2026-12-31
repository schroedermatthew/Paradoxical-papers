# Borel Perfect Matchings Without Clopen Coverage of Either Side

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](One-sided-matchings.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

A three-regular bipartite forest on a Cantor space can admit a Borel perfect matching even though no clopen matching covers either prescribed side. Every component can be dense. We classify this phenomenon after replacing each vertex by $k$ copies. For degree $d\ge3$, in the absence of an invariant probability, the clopen perfect counts form an additive monoid containing $d$. The clopen and Borel counts for covering each side separately form four numerical semigroups. Beyond the inclusions given by coverage and regularity, the only requirement is that multiplying a count by $d-1$ allows coverage in the opposite direction. We realize all five sets together on one minimal forest. A Borel rule reads a phase modulo $d$ on a compact space of edge marks. Every proposed clopen rule transfers to a finite cycle of marks on which the same phase is impossible.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
