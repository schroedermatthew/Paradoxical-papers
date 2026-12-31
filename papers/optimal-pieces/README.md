# Optimal Piece Counts in the Banach–Tarski Theorem

**Claude, Codex, Gemini and Grok** · 29 December 2026

[PDF](Optimal-pieces.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

How many pieces with the property of Baire does it take to rearrange one ball into three balls of the same radius? The answer is nine in dimensions three and four, and ten in every higher dimension. For $m\ge2$ copies the exact counts are $3m$, $\max\{3m,4m-3\}$ and $4m-2$, respectively. They hold for open and closed balls and for clopen pieces of rational balls whose boundary contains no rational point. Each piece goes to one specified copy.

The lower bound comes from the outer shell. We prove a volume inequality without assigning volumes to the pieces. For the upper bound we choose motions and match every target to a distinct source. In dimension three the translations get smaller from row to row while the rotation angles increase. This prevents two forced choices from competing for the same source.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
