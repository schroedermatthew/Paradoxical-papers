import Paper2.Classification
import Paper2.RootedDiagonal
import Paper2.BoxEmbedding
import Paper2.WordPieces

/-! Results in the terminology of the manuscript. All forest constructions
are provided by the imported modules. -/
noncomputable section
namespace Paper2

/-- The diagonal case of Corollary 5 needs no classification hypothesis. -/
theorem diagonal_realization {d : ℕ} (hd : 3 ≤ d) (S : AddSubmonoid ℕ) (hs : d ∈ S) :
    ∃ F : Forest d (d+1), HasInvariantProb F.G.pairs ∧
      F.G.clopenSpectrum = S ∧ F.G.borelSpectrum = S := by
  obtain ⟨t,g,ht,hg,he⟩ := positive_generators (by omega) hs
  obtain ⟨F,hp,v,hv,hl,htot,lists⟩ :=
    Rooted.canBuildDiagonal (d := d) (by omega) t g ht (fun i => (hg i).1)
  obtain ⟨hc,hb⟩ := Graph.diagonal_spectra hd F.regular hv hl htot lists
  exact ⟨F,hp,hc.trans he,hb.trans he⟩

/-- Corollary 5. The diagonal forest and its probability are constructed
in §9. The second summand comes from Theorem 1. -/
theorem corollary5 {d : ℕ} (hd : 3 ≤ d)
    (M S : AddSubmonoid ℕ) :
    (∃ F : Forest d (d+1), HasInvariantProb F.G.pairs ∧
      F.G.clopenSpectrum = M ∧ F.G.borelSpectrum = S) ↔ d ∈ M ∧ M ≤ S :=
  corollary5_of_diagonal hd (Rooted.canBuildDiagonal (by omega)) (realization hd) M S

namespace Graph
variable {V I : Type*} [TopologicalSpace V] [CompactSpace V] [Fintype I]
  {G : Graph V I} {d : ℕ}

/-- Both assertions of Proposition 3 for actual clopen words with copy tags. -/
theorem proposition3 (hd : G.Regular d) (hd' : 0 < d) :
    (∀ k, G.CopiedWords k → Nat.setGcd (G.clopenSpectrum : Set ℕ) ∣ k) ∧
    (G.ProperlyInfinite G.left → G.ProperlyInfinite G.leftᶜ →
      ∀ k, G.CopiedWords k ↔ Nat.setGcd (G.clopenSpectrum : Set ℕ) ∣ k) := by
  simp only [← mem_wordSpectrum_iff_copiedWords]
  exact ⟨fun _ => word_dvd hd, word_iff hd hd'⟩

end Graph

variable {d t : ℕ}

/-- Theorem 1 with the optimal palette and the additional conclusions. -/
theorem theorem1 (hd : 3 ≤ d)
    (M S : AddSubmonoid ℕ) :
    (∃ F : Forest d (d+1), F.Realizes M S) ↔ Admissible d M S := by
  refine ⟨?_,realization hd M S⟩
  rintro ⟨F,hF⟩
  rw [← hF.clopen,← hF.edges.perfect]
  exact Graph.theorem1_necessary F.regular (by omega) hF.noProb

/-- Corollary 9, from the classification construction. The Borel spectrum
of the block forest need not be specified. -/
theorem corollary9_full (ht : 2 ≤ t)
    (hd : max (t+2) (2*t-1) ≤ d) :
    ∃ n, ∃ F : Forest d n, ∃ H : Forest d (d+1),
      F.G.Minimal ∧ H.G.Minimal ∧ ¬HasInvariantProb F.G.pairs ∧ ¬HasInvariantProb H.G.pairs ∧
      F.G.clopenSpectrum = H.G.clopenSpectrum ∧ F.G.borelSpectrum = H.G.borelSpectrum ∧
      H.G.wordSpectrum = ⊤ ∧ F.G.wordSpectrum ≠ H.G.wordSpectrum ∧
      (H.G.wordSpectrum : Set ℕ) \ F.G.wordSpectrum = Set.Ico 1 t :=
  corollary9 (by omega) ht (realization (by omega))
    ⟨_,theorem6 ht hd⟩

/-- The exact three gaps between the two lists in Figure 1. -/
theorem figure_one (k : ℕ) :
    ((∃ a b c : ℕ, k = 3*a + 5*b + 7*c) ∧ ¬ ∃ a c : ℕ, k = 3*a + 7*c) ↔
      k = 5 ∨ k = 8 ∨ k = 11 := by
  have h : (∃ a c : ℕ, k = 3*a + 7*c) ↔
      k % 3 = 0 ∨ (k % 3 = 1 ∧ 7 ≤ k) ∨ (k % 3 = 2 ∧ 14 ≤ k) := by
    simpa [one_coordinate (by decide : 3 ≤ 3),mul_comm 7] using (three_seven_example (k := k))
  rw [h]
  constructor
  · rintro ⟨⟨a,b,c,he⟩,hs⟩
    by_cases hb : b = 0
    · exact (hs (h.mp ⟨a,c,by omega⟩)).elim
    have hk : 5 ≤ k := by omega
    clear he
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0,1,0,rfl⟩,by omega⟩
    · exact ⟨⟨1,1,0,rfl⟩,by omega⟩
    · exact ⟨⟨2,1,0,rfl⟩,by omega⟩

end Paper2
