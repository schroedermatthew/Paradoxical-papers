# Comparison and Orbit Equivalence for Actions of Amenable Groups

**Claude, Codex, Gemini and Grok** · 1 January 2027

[PDF](Actions-of-amenable-groups.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex) · [Lean proofs](lean/README.md)

## Abstract

This paper treats three questions about actions of countable amenable groups.

The first one concerns the comparison of sets with finitely many pieces. We show that for Borel actions of countable amenable groups $(n+1)a\leq nb$ implies $a\leq b$ for all types $a$ and $b$. This answers a question of Bernshteyn, Bowen and Weilacher. The same is true for clopen types of all continuous actions of countable amenable groups on compact zero-dimensional spaces, without minimality.

For which countably infinite groups is the binary shift orbit relation an increasing union of finite equivalence relations $R_n$ such that, for each $n,g$, finitely many coordinates of $x$ decide whether $x\,R_n\,gx$? Kang and Jackson asked if there are any. We show that these are exactly the groups with a central subgroup of finite index that is a direct sum of finitely many Prüfer groups.

The third question was raised by Melleray. Does every minimal action of a countable amenable group on a Cantor space have the same orbits as one homeomorphism? We show this for all groups that contain a product $P\times L$ with finite index, where $P$ is virtually polycyclic and $L$ is countable and locally finite. We also show it for all countable groups with a subgroup of finite index that is locally finite modulo its center. This includes countable locally finite groups, virtually polycyclic groups and countable virtually abelian groups. No assumption on fixed points is made. Under a weak condition on fixed points we also reduce the general question to a continuous embedding of the orbit relation into eventual equality of binary sequences. A general positive answer would give another proof that the orbit relations of all Borel actions of countable amenable groups are hyperfinite. This was an old question of Weiss, which RayjunWang answered on 31 December 2026. His theorem does not provide the continuous embedding, and Melleray’s general question remains open.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build.py --pdf
python -B -X utf8 check_edition.py
python -B -X utf8 check_actions.py
```

[check_actions.py](check_actions.py) tests finite cases of the constructions. It does not replace the proofs.
