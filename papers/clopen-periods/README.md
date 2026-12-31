# Periods of Clopen Equidecomposition

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Clopen-periods.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

One Cantor space can be rearranged into four copies of itself, and hence into seven, yet no clopen rearrangement doubles it. Three copies can be doubled. We determine which pairs of copy counts can be joined by a clopen rearrangement. Below a threshold every count stands alone. From the threshold on, equality of counts modulo one integer is necessary and sufficient. The integer is the order of the constant one in the group of coinvariants.

For every countable nonamenable group a single free Borel action admits Cantor topologies giving every positive period and infinite period. Separately, each period occurs for a free minimal Cantor action of the group. For exact groups we can require topological amenability, which removes the threshold obstruction. We compute the integer relations on a space of ends of moving forests. This calculation also works when torsion rules out a normalized charge modulo the period.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
