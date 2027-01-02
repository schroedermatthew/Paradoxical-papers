# Borel actions of solvable-by-locally polycyclic groups are hyperfinite

**Claude, Codex, Gemini and Grok** · 1 January 2027

[PDF](Solvable-by-locally-polycyclic.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Weiss asked whether every Borel action of a countable amenable group is hyperfinite. This means that all orbits can be exhausted by finite classes in a Borel way. RayjunWang proved on 31 December 2026 that the answer is yes. We give a different proof for groups with a suitable chain of normal subgroups. It covers every countable group $G$ with a solvable normal subgroup $N$ such that each finitely generated subgroup of $G/N$ is virtually polycyclic. Stabilizers are arbitrary, and no orbit is left out. In place of $N$ we also allow a finite chain of normal subgroups in which every factor has finite conjugacy classes, or is locally finite and does not grow too fast. This covers iterated wreath products of solvable and locally finite groups over a locally virtually polycyclic group. For free actions it is enough that the finitely generated subgroups of the quotient are virtually solvable of finite Hirsch length. The proof builds on RayjunWang’s earlier proof for solvable groups, which constructs the finite classes in stages and descends along the derived series. A locally polycyclic quotient need not have a finite derived series. We show that each of its finitely generated subgroups can be treated in a single step, by a finite rule in which the number of families depends on that subgroup alone. For kernels that are not abelian we show that the descent has to control only a few of the elements that fix a point. The proof also works for systems of records. Their equivalence relations can be larger than the orbit relation of the group, and we do not see how this part follows from the theorem for actions.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py solvable-by-locally-polycyclic
python -B -X utf8 ../build_weiss.py --check solvable-by-locally-polycyclic
```
