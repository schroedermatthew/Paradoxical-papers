import Paper3.Words

/-!
# Paper 3, §§8.1–8.4: Simultaneous realization of all six spectra and the word spectrum

Combines Theorem 1 (`Theorem1.realize_with`) and Proposition 7 (`Words.proposition7`) to exhibit
a single minimal `d`-regular `(d + 1)`-colored Cantor forest with no invariant probability
simultaneously realizing `(M, U₀, U₁, T₀, T₁, T₀ ∩ T₁)`, all Baire class 1 counts, and the
word spectrum `W(G) = gcd(M)ℕ₀`.
-/

namespace Paper3

/-- The same minimal forest realizes all six spectra, all Baire class one
counts and the word spectrum of Proposition 7. -/
theorem theorem1_with_words {d : ℕ} (hd : 3 ≤ d)
    {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = (U0 : Set ℕ) ∧
      G.clopenSide true = (U1 : Set ℕ) ∧
      G.borelSide false = (T0 : Set ℕ) ∧
      G.borelSide true = (T1 : Set ℕ) ∧
      G.borelPerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) ∧
      G.baireSide false = (T0 : Set ℕ) ∧
      G.baireSide true = (T1 : Set ℕ) ∧
      G.bairePerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) ∧
      Words.wordSpectrum G = {k : ℕ | Words.setGcd (M : Set ℕ) ∣ k} := by
  refine Theorem1.realize_with hd hadm
    (fun G => Words.wordSpectrum G = {k : ℕ | Words.setGcd (M : Set ℕ) ∣ k}) ?_
  intro _ m hm AF
  exact Words.proposition7 hd hm hadm.d_mem AF

end Paper3
