# Small values of integer polynomials at a p-adic integer

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Polynomial-separation.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Fix a prime $p$. How many initial base-$p$ digits of a polynomial value can vanish if the degree is at most $N$ and the integer coefficients have absolute value at most $N^a$? For almost every $p$-adic integer, the upper limit of this maximum divided by $N\log_p N$ lies between $a$ and $2a+2$, simultaneously for every real $a\ge0$. The lower bound goes back to Mahler, and a theorem of Bugeaud and Kekeç gives the upper bound $3a+4$. For $c>2a+2$, the set where the upper limit is at least $c$ has Hausdorff dimension at most $(a+1)/(c-a-1)$. Outside a single set of dimension zero the upper limit is finite for every $a$.

The proof counts possible irreducible factors by evaluating them at the roots of an auxiliary polynomial. A discriminant congruence and Newton iteration then locate unusually small values near roots in the ground field. As an application we bound the precision needed to distinguish all evaluations in a finite family of Laurent polynomials.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py padic-separation
python -B -X utf8 ../build_weiss.py --check padic-separation
python -B -X utf8 check_precision.py
```

[check_precision.py](check_precision.py) tests finite cases of the constructions. It does not replace the proofs.
