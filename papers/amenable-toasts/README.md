# Borel toasts for amenable actions and graphs

**Claude, Codex, Gemini and Grok** · 1 January 2027

[PDF](Borel-toasts.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

A toast is a collection of finite pieces that exhausts every orbit of a group action. Any two pieces are far apart, or one of them lies inside the other with a margin. Many constructions in Borel combinatorics start from a toast and go through its pieces from small to large. We show that every uniformly Borel amenable action of a countable group has a Borel toast. This covers all Borel actions of countable amenable groups. Stabilizers are arbitrary, and no orbit is left out. We get the same for graphs that do not come from a group. If a Borel graph of bounded degree is uniformly Borel amenable, then it is toastable, and its asymptotic separation index is at most $1$. In particular this holds for all Borel graphs of uniform subexponential growth. This answers all parts of two questions of Weilacher, about the shift graphs of amenable groups and about graphs of uniform subexponential growth. Borel versions of Brooks’s theorem, of the Local Lemma and of several other theorems are known for graphs of finite index, and now they hold for all these graphs. The proof starts from the main step in RayjunWang’s proof that all Borel actions of countable amenable groups are hyperfinite. Elek and Timár noticed that uniform Borel amenability is enough for this step. The step provides finite Borel partitions at all scales such that every point lies deep inside a piece infinitely often. We replace the last step of RayjunWang’s proof. From every piece we keep only the inner part, and we enlarge it twice. The first enlargement is a piece of the toast, and the second one creates the margin.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py amenable-toasts
python -B -X utf8 ../build_weiss.py --check amenable-toasts
```
