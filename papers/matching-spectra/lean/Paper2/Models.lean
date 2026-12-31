import Paper2.Spectra
import Paper2.OneSide
import Paper2.Forests

/-! The existence statements use bundled Cantor forests. The parameters
are the regular degree and the size of the palette, respectively. -/
noncomputable section
open TopologicalSpace
namespace Paper2

structure Forest (d n : ℕ) where
  V : Type
  [top : TopologicalSpace V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  [compact : CompactSpace V]
  [metrizable : MetrizableSpace V]
  [zeroDim : ZeroDimensionalSpace V]
  [perfect : PerfectSpace V]
  [nonempty : Nonempty V]
  G : Graph V (Fin n)
  regular : G.Regular d
  acyclic : G.graph.IsAcyclic

attribute [instance] Forest.top Forest.meas Forest.borel Forest.compact Forest.metrizable
  Forest.zeroDim Forest.perfect Forest.nonempty

namespace Forest
variable {d n : ℕ}

structure Realizes (F : Forest d n) (M S : AddSubmonoid ℕ) : Prop where
  minimal : F.G.Minimal
  noProb : ¬ HasInvariantProb F.G.pairs
  clopen : F.G.clopenSpectrum = M
  edges : F.G.EdgeLists S
  words : ∀ k, k ∈ F.G.wordSpectrum ↔ Nat.setGcd (M : Set ℕ) ∣ k
  expansion : ∀ E : Finset F.V, E.Nonempty →
    ((∀ x ∈ E, x ∈ F.G.left) ∨ ∀ x ∈ E, x ∉ F.G.left) →
    (d-1)*E.card+1 ≤ {y | ∃ x ∈ E, F.G.graph.Adj x y}.ncard

structure Threshold (F : Forest d n) (t : ℕ) : Prop where
  minimal : F.G.Minimal
  noProb : ¬ HasInvariantProb F.G.pairs
  clopen : (F.G.clopenSpectrum : Set ℕ) = {k | k = 0 ∨ t ≤ k}
  words : (F.G.wordSpectrum : Set ℕ) = {k | k = 0 ∨ t ≤ k}

end Forest

def Realization (d : ℕ) : Prop :=
  ∀ M S, Admissible d M S → ∃ F : Forest d (d+1), F.Realizes M S

def ThresholdExistence (d t : ℕ) : Prop :=
  ∃ n, ∃ F : Forest d n, F.Threshold t

/-- Corollary 9 from the two existence statements. -/
theorem corollary9 {d t : ℕ} (_hd : 3 ≤ d) (ht : 2 ≤ t)
    (h₁ : Realization d) (h₆ : ThresholdExistence d t) :
    ∃ n, ∃ F : Forest d n, ∃ H : Forest d (d+1),
      F.G.Minimal ∧ H.G.Minimal ∧ ¬HasInvariantProb F.G.pairs ∧ ¬HasInvariantProb H.G.pairs ∧
      F.G.clopenSpectrum = H.G.clopenSpectrum ∧ F.G.borelSpectrum = H.G.borelSpectrum ∧
      H.G.wordSpectrum = ⊤ ∧ F.G.wordSpectrum ≠ H.G.wordSpectrum ∧
      (H.G.wordSpectrum : Set ℕ) \ F.G.wordSpectrum = Set.Ico 1 t := by
  obtain ⟨n,F,hF⟩ := h₆
  have hsub := F.G.clopen_le_borel
  have hcof : (F.G.borelSpectrum : Set ℕ)ᶜ.Finite := by
    apply (Set.finite_Iio t).subset
    intro k hk
    change k < t
    refine lt_of_not_ge fun hk' => hk (hsub ?_)
    change k ∈ (F.G.clopenSpectrum : Set ℕ)
    rw [hF.clopen]
    exact Or.inr hk'
  obtain ⟨H,hH⟩ := h₁ _ _ ⟨F.G.degree_mem F.regular,hsub,hcof⟩
  have hdiv (k : ℕ) (hk : t ≤ k) : Nat.setGcd (F.G.clopenSpectrum : Set ℕ) ∣ k := by
    apply Nat.setGcd_dvd_of_mem
    rw [hF.clopen]
    exact Or.inr hk
  have hone : Nat.setGcd (F.G.clopenSpectrum : Set ℕ) ∣ 1 := by
    simpa using Nat.dvd_sub (hdiv (t+1) (by omega)) (hdiv t le_rfl)
  have hall (k : ℕ) : k ∈ H.G.wordSpectrum := (hH.words k).mpr (hone.trans (one_dvd _))
  refine ⟨n,F,H,hF.minimal,hH.minimal,hF.noProb,hH.noProb,hH.clopen.symm,
    hH.edges.perfect.symm,top_unique (fun k _ => hall k),?_,?_⟩
  · intro he
    have h : 1 ∈ (F.G.wordSpectrum : Set ℕ) := he.symm ▸ hall 1
    rw [hF.words] at h
    simp [show ¬t ≤ 1 by omega] at h
  · rw [hF.words]
    ext k
    simp only [Set.mem_sdiff,Set.mem_ofPred_eq,Set.mem_Ico,SetLike.mem_coe,hall,true_and]
    omega

end Paper2
