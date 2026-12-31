import Paper2.Paper

/-! # Numerical examples in §§1.2, 9 and 10.6

The two degree-four examples have different Borel spectra. In the first,
the Borel edge and clopen word tests disagree in both directions. In the
second, the infinitely many missing Borel counts force an invariant
probability on every graph with the stated spectra.
-/

namespace Paper2.NumericalExamples

def fourSix : AddSubmonoid ℕ where
  carrier := {k | ∃ a b : ℕ, k = 4*a + 6*b}
  zero_mem' := ⟨0,0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by omega⟩

def fromFour : AddSubmonoid ℕ where
  carrier := {k | k = 0 ∨ 4 ≤ k}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ 4 ≤ a at ha
    change b = 0 ∨ 4 ≤ b at hb
    change a + b = 0 ∨ 4 ≤ a + b
    omega

private theorem fourSix_gcd : Nat.setGcd (fourSix : Set ℕ) = 2 := by
  apply Nat.dvd_antisymm
  · have h₄ := Nat.setGcd_dvd_of_mem (show 4 ∈ (fourSix : Set ℕ) from ⟨1,0,rfl⟩)
    have h₆ := Nat.setGcd_dvd_of_mem (show 6 ∈ (fourSix : Set ℕ) from ⟨0,1,rfl⟩)
    exact Nat.dvd_sub h₆ h₄
  · apply Nat.dvd_setGcd_iff.mpr
    rintro _ ⟨a,b,rfl⟩
    omega

/-- §1.2. Two copies work by words but fail on Borel edges. Five copies
give the reverse comparison on the very same minimal forest. -/
theorem word_comparison :
    ∃ F : Forest 4 5, F.Realizes fourSix fromFour ∧
      (∀ k, F.G.CopiedWords k ↔ 2 ∣ k) ∧
      F.G.CopiedWords 2 ∧ 2 ∉ F.G.borelSpectrum ∧
      5 ∈ F.G.borelSpectrum ∧ ¬ F.G.CopiedWords 5 := by
  have ha : Admissible 4 fourSix fromFour := by
    refine ⟨⟨1,0,rfl⟩,?_,(Set.finite_Iio 4).subset ?_⟩
    · rintro _ ⟨a,b,rfl⟩
      change 4*a + 6*b = 0 ∨ 4 ≤ 4*a + 6*b
      omega
    · intro k hk
      exact lt_of_not_ge (fun h => hk (Or.inr h))
  obtain ⟨F,h⟩ := (theorem1 (by decide : 3 ≤ 4) _ _).mpr ha
  have words (k) : F.G.CopiedWords k ↔ 2 ∣ k := by
    rw [← Graph.mem_wordSpectrum_iff_copiedWords,h.words,fourSix_gcd]
  refine ⟨F,h,words,(words 2).mpr dvd_rfl,?_,?_,fun h₅ => (by decide : ¬ 2 ∣ 5) ((words 5).mp h₅)⟩
  · rw [h.edges.perfect]
    change ¬ (2 = 0 ∨ 4 ≤ 2)
    decide
  · rw [h.edges.perfect]
    exact Or.inr (by decide : 4 ≤ 5)

def multiples (n : ℕ) : AddSubmonoid ℕ where
  carrier := {k | n ∣ k}
  zero_mem' := dvd_zero _
  add_mem' := dvd_add

private theorem infinite_gaps {n : ℕ} (hn : 2 ∣ n) :
    (multiples n : Set ℕ)ᶜ.Infinite := by
  intro fin
  obtain ⟨b,hb⟩ := fin.bddAbove
  have h : 2*b+1 ∈ (multiples n : Set ℕ)ᶜ := by
    intro hk
    have : 2 ∣ 2*b+1 := hn.trans hk
    omega
  have := hb h
  omega

/-- §9. The two spectra differ already at two copies and both have
infinitely many gaps. The forest uses the five colors of Corollary 5. -/
theorem invariant_pair :
    ∃ F : Forest 4 5, HasInvariantProb F.G.pairs ∧
      F.G.clopenSpectrum = multiples 4 ∧ F.G.borelSpectrum = multiples 2 ∧
      2 ∉ F.G.clopenSpectrum ∧ 2 ∈ F.G.borelSpectrum ∧
      (F.G.clopenSpectrum : Set ℕ)ᶜ.Infinite ∧ (F.G.borelSpectrum : Set ℕ)ᶜ.Infinite := by
  have sub : multiples 4 ≤ multiples 2 := fun _ h => (by decide : 2 ∣ 4).trans h
  obtain ⟨F,hp,hc,hb⟩ := (corollary5 (by decide : 3 ≤ 4) _ _).mpr ⟨dvd_rfl,sub⟩
  refine ⟨F,hp,hc,hb,?_⟩
  rw [hc,hb]
  exact ⟨(by decide : ¬ 4 ∣ 2),dvd_rfl,infinite_gaps (by decide),infinite_gaps dvd_rfl⟩

/-- The Borel spectrum alone forces the invariant probability in §9.
This holds for arbitrary regular graphs of positive degree. -/
theorem requires_probability {V I : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] [Fintype I] {G : Graph V I} {d : ℕ}
    (hd : G.Regular d) (pos : 0 < d) (hb : G.borelSpectrum = multiples 2) :
    HasInvariantProb G.pairs := by
  by_contra h
  have fin := Graph.cofinite_borel hd pos h
  rw [hb] at fin
  exact infinite_gaps dvd_rfl fin

/-- §10.6. In degrees five and seven the clopen edge and word counts
both omit just one. Either side can be the properly infinite side. -/
theorem five_seven {d : ℕ} (hd : d = 5 ∨ d = 7) (left : Bool) :
    ∃ F : Forest d (d-2 + d*2*(2+1)), F.Threshold 2 ∧
      (F.G.ProperlyInfinite F.G.left ↔ left = true) ∧
      (F.G.ProperlyInfinite F.G.leftᶜ ↔ left = false) ∧
      ∀ k, (k ∈ F.G.clopenSpectrum ↔ k ≠ 1) ∧ (F.G.CopiedWords k ↔ k ≠ 1) := by
  obtain ⟨F,h,hl,hr⟩ := theorem6_asymmetric (d := d) (by omega) left
  refine ⟨F,h,hl,hr,fun k => ?_⟩
  rw [← Graph.mem_wordSpectrum_iff_copiedWords]
  change (k ∈ (F.G.clopenSpectrum : Set ℕ) ↔ k ≠ 1) ∧ (k ∈ (F.G.wordSpectrum : Set ℕ) ↔ k ≠ 1)
  rw [h.clopen,h.words]
  simp only [Set.mem_ofPred_eq]
  omega

end Paper2.NumericalExamples
