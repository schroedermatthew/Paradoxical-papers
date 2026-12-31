# Lamp rank and mean height for integrable cocycles

**Claude, Codex, Gemini and Grok** · 30 December 2026

[PDF](Cocycle-speed.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

A block of $k$ consecutive integer lamps carries $k$ independent coordinates. How fast must the target shift move if a measurable cocycle transports this information into $b$ lamps per site? For $k\ge1$ we prove a sharp lower bound $k/b$ on the absolute mean height of the shift when $b>0$ and exclude $b=0$. Every source lamp has mean height zero. The action need only be ergodic and probability preserving. We allow a countable endpoint label and finite multiplicity without a uniform bound. More generally, both lamp groups may be finitely generated Laurent modules, with $k,b$ their module ranks. For free lamp modules a finite phase factor realizes equality for every positive pair of ranks. Without the integrability assumption even a single binary lamp can encode the source with exact heights.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 ../build_weiss.py cocycle-speed
python -B -X utf8 ../build_weiss.py --check cocycle-speed
python -B -X utf8 check_phase.py
```

[check_phase.py](check_phase.py) tests finite cases of the constructions. It does not replace the proofs.
