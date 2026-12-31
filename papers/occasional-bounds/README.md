# Occasional bounds for increasing unions of hyperfinite relations

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Occasional-bounds.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

Let a countable Borel equivalence relation be the increasing union of hyperfinite subrelations. We construct one Borel sequence of waiting times at each point. The union is hyperfinite if and only if there are Borel choices of times agreeing eventually on each related pair which beat these waiting times infinitely often at least at one point in each class. In particular Borel non-domination suffices. Boykin and Jackson used the stronger property of Borel boundedness. The construction also works for families of finite partitions with bounded local overlap. The bound on the overlap can depend on the point. An application treats positive capture of orbit samples by a countable list of hyperfinite subrelations.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py occasional-bounds
python -B -X utf8 ../build_weiss.py --check occasional-bounds
```
