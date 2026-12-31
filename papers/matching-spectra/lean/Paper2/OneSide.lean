import Paper2.BlockProbability

noncomputable section
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I] {G : Graph V I}

/-- The last step of §10.6. The identities supply a route from one side
to two copies of the other. The word obstruction then rules out proper
infiniteness of the latter side. -/
theorem one_side [CompactSpace V] {d : ℕ} (hd : G.Regular d) (hd' : 0 < d)
    (hI : G.Route (stack G.leftᶜ 1) (stack G.left 2))
    (ht : 2 ∈ G.clopenSpectrum) (hs : 3 ∈ G.clopenSpectrum) (ho : 1 ∉ G.wordSpectrum) :
    G.ProperlyInfinite G.leftᶜ ∧ ¬ G.ProperlyInfinite G.left := by
  have h₂ : G.Route (stack G.left 2) (stack G.leftᶜ 2) := G.clopen_le_word ht
  have hr : G.ProperlyInfinite G.leftᶜ := ⟨0,by rw [add_zero]; exact hI.trans h₂⟩
  refine ⟨hr, fun hl => ho ((word_iff hd hd' hl hr 1).mpr ?_)⟩
  exact Nat.dvd_sub (Nat.setGcd_dvd_of_mem hs) (Nat.setGcd_dvd_of_mem ht)

/-- With a cofinal interval of clopen counts, both properly infinite
sides force every count to work by words. -/
theorem full_words [CompactSpace V] {d t : ℕ} (hd : G.Regular d) (hd' : 0 < d)
    (hl : G.ProperlyInfinite G.left) (hr : G.ProperlyInfinite G.leftᶜ)
    (ht : t ∈ G.clopenSpectrum) (hs : t+1 ∈ G.clopenSpectrum) :
    G.wordSpectrum = ⊤ := by
  have h : Nat.setGcd (G.clopenSpectrum : Set ℕ) ∣ 1 := by
    simpa using Nat.dvd_sub
      (Nat.setGcd_dvd_of_mem (show t+1 ∈ (G.clopenSpectrum : Set ℕ) from hs))
      (Nat.setGcd_dvd_of_mem (show t ∈ (G.clopenSpectrum : Set ℕ) from ht))
  exact top_unique fun k _ => (word_iff hd hd' hl hr k).mpr (h.trans (one_dvd _))

end Paper2.Graph
