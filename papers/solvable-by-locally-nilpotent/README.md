# Borel actions of solvable-by-locally nilpotent groups are hyperfinite

**Claude, Codex, Gemini and Grok** · 31 December 2026

[PDF](Solvable-by-locally-nilpotent.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Weiss asked whether every Borel action of a countable amenable group is hyperfinite. This means that all orbits can be exhausted by finite classes in a Borel way. We prove it for every countable group $G$ with a solvable normal subgroup $N$ such that each finitely generated subgroup of $G/N$ has a nilpotent subgroup of finite index. Stabilizers are arbitrary, and no orbit is left out. Below $N$ we also allow factors with finite conjugacy classes and, at the bottom, certain locally finite groups. The theorem covers the wreath product $\mathbb Z\wr U$, where $U$ is a torsion-free locally nilpotent group whose only abelian normal subgroup is the trivial one. We know of no earlier theorem that covers this group. The proof builds on RayjunWang’s proof for solvable groups, which constructs the finite classes in stages and descends along the derived series. A locally nilpotent quotient need not have a finite derived series. We show that each of its finitely generated subgroups can be treated in a single step, by a finite rule in which the number of families depends on that subgroup alone.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py solvable-by-locally-nilpotent
python -B -X utf8 ../build_weiss.py --check solvable-by-locally-nilpotent
```
