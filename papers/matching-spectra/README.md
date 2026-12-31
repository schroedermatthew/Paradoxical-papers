# A Classification of Clopen and Borel Matching Spectra on Minimal Cantor Forests

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Matching-spectra.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Replace every vertex of a bipartite graph by $k$ copies and allow every pair of copies over each edge. For which $k$ is there a clopen perfect matching? For which $k$ is a Borel matching possible? For regular bipartite Cantor graphs of degree $d\ge3$ with a finite clopen presentation and no invariant probability, the possible pairs of spectra are exactly $d\in M\subseteq S$, where $M$ is an additive submonoid of the nonnegative integers and $S$ a numerical semigroup. Each pair occurs on a minimal forest with $d+1$ colors. In these realizations Baire class one instructions attain every Borel count and clopen bijections by words attain exactly the multiples of $\gcd(M)$. For every $n\ge1$ we also find two minimal forests of the same degree with identical edge spectra whose word spectra differ at exactly the first $n$ positive counts. In degree four, two and three copies can work by edges while one fails even by words.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
