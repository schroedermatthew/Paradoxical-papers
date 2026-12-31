import Paper1.Audit

/-!
# Paper 1: Clopen and Borel Perfect Matchings with Prescribed Coverage

Theorem O (clopen Tutte theorem), Theorem A (clopen Hall theorem), Theorem B (simultaneous Borel
matching) and Theorem C (prescribed coverage), with everything they use. Also Lemma 4.1 with its
constants, Corollary 2.1, Proposition 6.2 (one space for all graphs) with Section 6.6, the two consequences of
Theorem B in Section 7.5, Theorem 8.1 (clopen Tarski alternative), Corollaries 8.2 to 8.5, Theorem
9.1 (generic actions) with Corollaries 9.2 and 9.3 and Proposition 9.4, and Theorem 9.5
(prescribed singleton fibers) with Section 9.6.

Start with `Paper1/Paper.lean` for Theorems O and A, with `Paper1/TheoremCa.lean`,
`Paper1/TheoremCb.lean`, `Paper1/TheoremC.lean` and `Paper1/TheoremCd.lean` for parts (a), (b),
(c) and (d) of Theorem C, and with the end of `Paper1/TheoremB.lean` for Theorem B. They state the
results in the paper's own terms. `Paper1/DirectProof.lean` contains the second proof of Theorem
B. Corollary 2.1 and Lemmas 3.1 to 3.3 are in `Paper1/Statements.lean`, Lemma 4.1 is in
`Paper1/Lemma41.lean`, and the remarks of Section 1 are in `Paper1/Section1.lean`. The later results are in
`Paper1/OneSpace.lean`, `Paper1/Example66.lean`, `Paper1/FixedDistance.lean`, `Paper1/Consequences.lean`,
`Paper1/BaireParadox.lean`, `Paper1/Tarski.lean`, `Paper1/Means.lean`,
`Paper1/Equidecomposition.lean`, `Paper1/Schreier.lean`, `Paper1/NoSides.lean`,
`Paper1/Theorem91.lean`, `Paper1/Measured.lean`, `Paper1/Corollary92.lean`,
`Paper1/Corollary93.lean`, `Paper1/FreePieces.lean`, `Paper1/Proposition94.lean`,
`Paper1/Theorem95.lean` and `Paper1/Descent.lean`.
Printed specializes stronger results to the hypotheses in the text. WorkedExamples checks
the cutoff and the examples in Section 8. Coverage connects relative and ambient clopenness
and checks the choice of orbits. ForestExample supplies the second example for Proposition 9.4.
-/
