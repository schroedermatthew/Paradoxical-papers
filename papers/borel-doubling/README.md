# Finite Borel Doubling, Pairing and Compression

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Borel-doubling.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Three copies of a Cantor space can be rearranged into two by finitely many clopen pieces even though two copies cannot be packed into one by finitely many Borel pieces. More generally the least number of copies admitting Borel doubling can be any prescribed positive integer. For each threshold greater than one we obtain a free minimal action of the free group of countably infinite rank. This gives negative answers to the plain paradoxes question of Bernshteyn, Bowen and Weilacher and to the finite paradoxicality part of a problem of Frisch, Kechris, Shinko and Vidnyánszky.

For a compact metrizable action of a finitely generated group without invariant probability, the square of every orbit graph coming from a finite symmetric generating set has a Borel perfect matching. Two steps are sometimes necessary. We characterize finite Borel compression by bounded-step partitions into rays and give quantitative restrictions on such partitions on the test spaces. Whether a compression always exists remains unresolved here.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.
