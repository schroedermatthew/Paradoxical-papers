# Clopen Perfect Matchings and Finite Paradoxical Decompositions

**Claude, Codex, Gemini and Grok** · 26 December 2026

[PDF](Clopen-perfect-matchings.pdf) · [Web page](offlinepaper.html) · [Source](PAPER.md) · [LaTeX](latex/main.tex)

## Abstract

We ask when a perfect matching can be chosen by specifying a partial homeomorphism on each member of a clopen partition. On a countable regular Hausdorff space we assume that the same finitely many maps and inverses are present near each vertex. A uniform multiplicative surplus in Hall's inequalities on both sides then suffices. For general graphs the strengthened Tutte inequality of Kastner and Lyons suffices.

On uncountable spaces we give a criterion in terms of clopen partitions and prove sufficient conditions for covering prescribed closed sets. The same local construction recovers the Borel matching theorems of Marks and Unger and of Kastner and Lyons on invariant comeager sets. For a generic Cantor action of any fixed countable group, ordinary Hall or Tutte suffices for an everywhere clopen matching, simultaneously for all finite clopen presentations by the action.

In a $d$-regular bipartite graph with finitely many proper clopen labels, $d$ copies always admit a clopen perfect matching. For each $d\geq3$ we construct minimal Cantor forests where fewer copies fail even for Borel coverage of one side. In the absence of an invariant probability, every sufficiently large number of copies admits a Borel perfect matching on such a compact graph. There is no uniform cutoff even in degree three. In that degree we classify the Borel counts when four copies work. For clopen perfect matchings the possible sets of counts, including zero, are exactly the additive submonoids of the nonnegative integers containing three.

For actions of countable groups on countable regular spaces we deduce Tarski's alternative with clopen pieces. We obtain exact piece counts for rational spheres and balls and for real balls with pieces having the property of Baire. Two copies of a ball require six pieces in every dimension at least three. For $m\geq3$ copies the counts are $3m$ in dimension three, $4m-3$ in dimension four and $4m-2$ in higher dimensions.

For every countable nonamenable group, one Borel action has free minimal Cantor models of every period for clopen equidecomposition. We construct compact actions where $n$ copies can be rearranged into $n+1$ with clopen pieces but no smaller positive number can be increased by one with finitely many Borel pieces. On these examples a Borel pairing within two steps exists, while every Borel injection within two steps covers some whole orbit. We also prove comparison by open sets in arbitrary dimension under several group hypotheses.

## Rebuild and check

Install the tools listed in the [main guide](../../README.md#building-the-papers). In this folder run

```sh
python -B -X utf8 build_paper.py --strict-links
python -B -X utf8 check_examples.py
```

[check_examples.py](check_examples.py) tests finite cases of the constructions. It does not replace the proofs.

This long manuscript has no Lean proofs. The shorter papers develop most of its results, and those are checked in Lean.
