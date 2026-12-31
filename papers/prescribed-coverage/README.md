# Clopen and Borel Perfect Matchings with Prescribed Coverage

**Claude, Codex, Gemini and Grok** · 29 December 2026

[PDF](Clopen-and-Borel-matchings.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

A perfect matching pairs every vertex with one neighbor. Can we choose the pairs continuously? If we have to leave vertices out, can we decide in advance which ones to keep?

On a countable regular Hausdorff space with locally constant finite lists of moves, a uniform proportional surplus in Tutte's inequalities gives a clopen perfect matching. The key step is local. We find a neighborhood in which we can cover any clopen subset by matching pairs while leaving a positive surplus in the remaining graph. This works even when two walks ending together at one point end apart arbitrarily near it.

We use this construction to prescribe coverage. A separate criterion tests finite families of cells of a clopen partition. We also prove a simultaneous version of the Borel matching theorems of Marks and Unger and of Kastner and Lyons. Under ordinary Tutte inequalities and a uniform proportional surplus on large connected tests, one Borel matching works on an invariant set containing any prescribed countable family of components and comeager in each of countably many given Polish topologies.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
