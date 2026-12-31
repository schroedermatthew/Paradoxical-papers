# How many bits does a lamplighter height need?

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Lamplighter-queries.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Give every element of the integer lamplighter group an independent fair bit. We ask for a rule whose value increases by one under the shift and stays fixed under a unit lamp change, modulo any integer $m\ge2$. If each equation can fail with probability $\delta$, the least observation radius has order $\delta^{-2}$. The logarithm of the least number of input bits has order $\delta^{-1}\log(1/\delta)$. We obtain the same orders when a randomized algorithm chooses its next address from earlier answers and pays only for queries it makes. The lower bounds allow a fixed additional error in reproducing the rule. They already hold for one balanced threshold of a rank required only to increase under two forward moves. The proof conditions a Walsh spectral sample on its shape and counts its possible translations.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py lamplighter-queries
python -B -X utf8 ../build_weiss.py --check lamplighter-queries
python -B -X utf8 check_queries.py
```

[check_queries.py](check_queries.py) tests finite cases of the constructions. It does not replace the proofs.
