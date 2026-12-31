import Paper2.CopyMatching

noncomputable section
open Classical
namespace Paper2
def Admissible (d : ℕ) (M S : AddSubmonoid ℕ) : Prop :=
  d ∈ M ∧ M ≤ S ∧ (S : Set ℕ)ᶜ.Finite

namespace Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I]
  {G : Graph V I} {d : ℕ} {A : Set V}

def clopenCoverage (G : Graph V I) (A : Set V) : AddSubmonoid ℕ where
  carrier := {k | ∃ w, G.Offers A w k}
  zero_mem' := ⟨0, ⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,.const 0,by simp,by simp⟩⟩
  add_mem' := by
    rintro a b ⟨w,h⟩ ⟨u,g⟩
    refine ⟨w+u,⟨⟨?_,?_⟩,h.lc.add g.lc,?_,?_⟩⟩
    · intro x i hx
      simp [h.off _ _ hx,g.off _ _ hx]
    · intro x i hx
      simp [h.symm _ _ hx,g.symm _ _ hx]
    · intro x hx
      simpa [Finset.sum_add_distrib] using add_le_add (h.source x hx) (g.source x hx)
    · intro x hx
      simpa [Finset.sum_add_distrib] using add_le_add (h.target x hx) (g.target x hx)

theorem clopen_le_coverage (G : Graph V I) (A : Set V) : G.clopenSpectrum ≤ G.clopenCoverage A := by
  rintro k ⟨w,h,hl⟩
  exact ⟨w,h.toValid,hl,fun x _ => (h.total x).ge,fun x _ => (h.total x).le⟩

theorem both_to_baire {k : ℕ} (hl : k ∈ G.clopenCoverage G.left)
    (hr : k ∈ G.clopenCoverage G.leftᶜ) : k ∈ G.baireSpectrum := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hr
  exact baire_of_clopen_offers ha hb

variable [MeasurableSpace V] [BorelSpace V]

def borelCoverage (G : Graph V I) (A : Set V) : Set ℕ :=
  {k | ∃ w, G.Capacity A w k ∧ Measurable w}

omit [BorelSpace V] in
theorem borel_le_coverage (G : Graph V I) (A : Set V) :
    (G.borelSpectrum : Set ℕ) ⊆ G.borelCoverage A := by
  rintro k ⟨w,h,hl⟩
  exact ⟨w,⟨h.toValid,fun x _ => (h.total x).ge,fun x _ => (h.total x).le⟩,hl⟩

theorem coverage_mono (G : Graph V I) (A : Set V) :
    (G.clopenCoverage A : Set ℕ) ⊆ G.borelCoverage A := by
  rintro k ⟨w,h⟩
  exact ⟨w,⟨h.toValid,h.source,h.target⟩,(BaireOne.of_lc h.lc).measurable⟩

/-- Necessity in Corollary 5, valid for every regular graph. -/
theorem degree_and_inclusion (hd : G.Regular d) :
    d ∈ G.clopenSpectrum ∧ G.clopenSpectrum ≤ G.borelSpectrum :=
  ⟨G.degree_mem hd,G.clopen_le_borel⟩

/-- Necessity in Theorem 1. -/
theorem theorem1_necessary [CompactSpace V] (hd : G.Regular d) (hd' : 0 < d)
    (h : ¬ HasInvariantProb G.pairs) : Admissible d G.clopenSpectrum G.borelSpectrum :=
  ⟨G.degree_mem hd,G.clopen_le_borel,cofinite_borel hd hd' h⟩

structure EdgeLists (G : Graph V I) (S : AddSubmonoid ℕ) : Prop where
  perfect : G.borelSpectrum = S
  baire : G.baireSpectrum = (S : Set ℕ)
  clopen : ∀ A, A = G.left ∨ A = G.leftᶜ → G.clopenCoverage A = S
  borel : ∀ A, A = G.left ∨ A = G.leftᶜ → G.borelCoverage A = (S : Set ℕ)

/-- §8.2. One pair of offers for each generator and an upper bound for
Borel coverage in both directions determine all six lists. -/
theorem edge_lists {J : Type*} {n : J → ℕ} {S : AddSubmonoid ℕ} (hd : G.Regular d)
    (hs : AddSubmonoid.closure (insert d (Set.range n)) = S)
    (hgen : ∀ A, A = G.left ∨ A = G.leftᶜ → ∀ j, n j ∈ G.clopenCoverage A)
    (hbound : ∀ A, A = G.left ∨ A = G.leftᶜ → G.borelCoverage A ⊆ (S : Set ℕ)) :
    G.EdgeLists S := by
  have hlo (A : Set V) (ha : A = G.left ∨ A = G.leftᶜ) : S ≤ G.clopenCoverage A := by
    rw [← hs,AddSubmonoid.closure_le]
    rintro _ (rfl | ⟨j,rfl⟩)
    · exact G.clopen_le_coverage A (G.degree_mem hd)
    · exact hgen A ha j
  have h₀ : (S : Set ℕ) ⊆ G.baireSpectrum := fun _ hk =>
    both_to_baire (hlo _ (.inl rfl) hk) (hlo _ (.inr rfl) hk)
  have h₁ := (G.borel_le_coverage G.left).trans (hbound _ (.inl rfl))
  exact ⟨le_antisymm h₁ (h₀.trans G.baire_le_borel),
    Set.Subset.antisymm (G.baire_le_borel.trans h₁) h₀,
    fun A ha => le_antisymm ((G.coverage_mono A).trans (hbound A ha)) (hlo A ha),
    fun A ha => Set.Subset.antisymm (hbound A ha)
      (Set.Subset.trans (hlo A ha) (G.coverage_mono A))⟩

end Graph
end Paper2
