import Paper11.Realization

/-!
# Paper 11: Theorem A and Corollaries B and C (Section 1.2)

The possible spectra of minimal regular Cantor forests with an invariant probability are exactly the triples of monoids with `d ∈ M ⊆ T₀ ∩ T₁`, `h T₀ ⊆ T₁` and `h T₁ ⊆ T₀`.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 Topology

variable {d : ℕ}

/-- **The graphs of the classification** (Section 1.1): a `d`-regular bipartite forest on a Cantor space with finitely many colors. The list `C, C₀, C₁, B, B₀, B₁` consists of its six
spectra, and `P` is the further condition of the theorem. -/
def Occurs (d : ℕ) (P : ∀ {V I : Type} [TopologicalSpace V], ColorGraph V I → Prop) (C C₀ C₁ B B₀ B₁ : Set ℕ) : Prop :=
  ∃ (V I : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (_ : Fintype I) (G : ColorGraph V I), IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ P G ∧
    G.clopenPerfect = C ∧ G.clopenSide false = C₀ ∧ G.clopenSide true = C₁ ∧ G.borelPerfect = B ∧ G.borelSide false = B₀ ∧ G.borelSide true = B₁

/-- **The lists of Theorem A**: they come from three monoids with the conditions of the theorem. -/
def Classified (d : ℕ) (C C₀ C₁ B B₀ B₁ : Set ℕ) : Prop :=
  ∃ M T₀ T₁ : AddSubmonoid ℕ, Admissible d M T₀ T₁ ∧ C = M ∧ C₀ = M ∧ C₁ = M ∧ B = (T₀ : Set ℕ) ∩ T₁ ∧ B₀ = T₀ ∧ B₁ = T₁

/-- A Cantor space has the separation properties that the measure theory uses. -/
theorem separation_of_cantor {V : Type} [TopologicalSpace V] (h : IsCantor V) : CompactSpace V ∧ T2Space V ∧ TotallyDisconnectedSpace V ∧ SecondCountableTopology V := by
  have := h.compact
  have := h.metrizable
  let := TopologicalSpace.metrizableSpaceMetric V
  have h2 : TotallyDisconnectedSpace V := by
    refine ⟨fun s _ hs x hx y hy => by_contra fun hne => ?_⟩
    obtain ⟨U, hU, hxU, hUy⟩ := h.clopenBasis.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set V) from hne) isOpen_compl_singleton
    exact hUy (hs.subset_isClopen hU ⟨x, hx, hxU⟩ hy) rfl
  exact ⟨inferInstance, inferInstance, h2, inferInstance⟩

/-- The necessary conditions, for an invariant probability of full support. -/
theorem classified_of_fullSupport (hd : 0 < d) {V I : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [Fintype I] {G : ColorGraph V I} (hreg : G.Regular d)
    (hfull : G.HasFullSupportInvariantProb) : Classified d G.clopenPerfect (G.clopenSide false) (G.clopenSide true) G.borelPerfect (G.borelSide false) (G.borelSide true) := by
  obtain ⟨M, T₀, T₁, h1, h2⟩ := necessary G hd hreg hfull
  exact ⟨M, T₀, T₁, h1, h2.clopenPerfect, h2.clopenSide false, h2.clopenSide true, h2.borelPerfect, h2.borelSide_zero, h2.borelSide_one⟩

/-- **Theorem A (invariant classification).** For `d ≥ 3` the six spectra of the minimal `d`-regular Cantor forests with an invariant probability are exactly the lists
`C = C₀ = C₁ = M`, `B₀ = T₀`, `B₁ = T₁`, `B = T₀ ∩ T₁` for three monoids with `d ∈ M ⊆ T₀ ∩ T₁`, `h T₀ ⊆ T₁` and `h T₁ ⊆ T₀`, where `h = d - 1`. -/
theorem theoremA (hd : 3 ≤ d) (C C₀ C₁ B B₀ B₁ : Set ℕ) :
    Occurs d (fun G => G.Minimal ∧ G.HasInvariantProb) C C₀ C₁ B B₀ B₁ ↔ Classified d C C₀ C₁ B B₀ B₁ := by
  constructor
  · rintro ⟨V, I, _, _, _, _, G, hV, -, hreg, ⟨hmin, ⟨ν⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, _, _⟩ := separation_of_cantor hV
    exact classified_of_fullSupport (by omega) hreg ⟨ν, full_support_of_minimal hmin ν⟩
  · rintro ⟨M, T₀, T₁, h, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨V, _, _, _, G, ν, μ, hG⟩ := exists_realization hd h
    exact ⟨V, Fin (d + 1), inferInstance, inferInstance, inferInstance, inferInstance, G, hG.cantor, hG.forest, hG.regular, ⟨hG.minimal, ⟨ν⟩⟩, hG.spectra.clopenPerfect,
      hG.spectra.clopenSide false, hG.spectra.clopenSide true, hG.spectra.borelPerfect, hG.spectra.borelSide_zero, hG.spectra.borelSide_one⟩

/-- **Theorem A, the realization.** Every such triple is realized with `d + 1` colors. In this realization all Borel counts, for one side or for both, have instructions of Baire class
one. -/
theorem theoremA_realization (hd : 3 ≤ d) {M T₀ T₁ : AddSubmonoid ℕ} (h : Admissible d M T₀ T₁) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (G : ColorGraph V (Fin (d + 1))), IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧
      G.HasInvariantProb ∧ G.clopenPerfect = M ∧ G.clopenSide false = M ∧ G.clopenSide true = M ∧ G.borelSide false = T₀ ∧ G.borelSide true = T₁ ∧
        G.borelPerfect = (T₀ : Set ℕ) ∩ T₁ ∧ G.baireSide false = G.borelSide false ∧ G.baireSide true = G.borelSide true ∧ G.bairePerfect = G.borelPerfect := by
  obtain ⟨V, i1, i2, i3, G, ν, μ, hG⟩ := exists_realization hd h
  exact ⟨V, i1, i2, i3, G, hG.cantor, hG.forest, hG.regular, hG.minimal, ⟨ν⟩, hG.spectra.clopenPerfect, hG.spectra.clopenSide false, hG.spectra.clopenSide true,
    hG.spectra.borelSide_zero, hG.spectra.borelSide_one, hG.spectra.borelPerfect, by rw [hG.baireSide_zero, hG.spectra.borelSide_zero],
    by rw [hG.baireSide_one, hG.spectra.borelSide_one], by rw [hG.bairePerfect, hG.spectra.borelPerfect]⟩

/-- **The color bound.** With `d` colors every color matches everyone, so one copy has a clopen perfect matching. -/
theorem one_mem_of_colors {V : Type} [TopologicalSpace V] {G : ColorGraph V (Fin d)} (hd : 0 < d) (hreg : G.Regular d) : 1 ∈ G.clopenPerfect := by
  classical
  have h1 : ∀ x i, x ∈ G.active i := fun x i => by
    have h2 : (Finset.univ.filter fun i => x ∈ G.active i) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hreg x, Fintype.card_fin])
    have h3 : i ∈ Finset.univ.filter fun i => x ∈ G.active i := by rw [h2]; exact Finset.mem_univ i
    exact (Finset.mem_filter.1 h3).2
  let c : Fin d := ⟨0, hd⟩
  rw [ColorGraph.mem_clopenPerfect_iff_load]
  refine ⟨fun _ i => if i = c then 1 else 0, ⟨⟨fun x i hi => absurd (h1 x i) hi, fun _ _ _ => rfl⟩, fun x => ?_⟩, IsLocallyConstant.const _⟩
  rw [Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ _)]

/-- **The color bound is sharp** whenever `1 ∉ M`: no `d`-regular graph with `d` colors has the clopen perfect spectrum `M`. -/
theorem colors_sharp {M : AddSubmonoid ℕ} (hd : 0 < d) (hM : 1 ∉ M) {V : Type} [TopologicalSpace V] {G : ColorGraph V (Fin d)} (hreg : G.Regular d) : G.clopenPerfect ≠ M := fun h =>
  hM (by have h1 := one_mem_of_colors hd hreg; rw [h] at h1; exact h1)

/-- **Corollary B.** The same classification holds if minimality is dropped and the invariant probability is required to have full support. -/
theorem corollaryB (hd : 3 ≤ d) (C C₀ C₁ B B₀ B₁ : Set ℕ) :
    Occurs d (fun G => G.HasFullSupportInvariantProb) C C₀ C₁ B B₀ B₁ ↔ Classified d C C₀ C₁ B B₀ B₁ := by
  constructor
  · rintro ⟨V, I, _, _, _, _, G, -, -, hreg, hfull, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact classified_of_fullSupport (by omega) hreg hfull
  · rintro ⟨M, T₀, T₁, h, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨V, _, _, _, G, ν, μ, hG⟩ := exists_realization hd h
    exact ⟨V, Fin (d + 1), inferInstance, inferInstance, inferInstance, inferInstance, G, hG.cantor, hG.forest, hG.regular, ⟨ν, hG.support⟩, hG.spectra.clopenPerfect,
      hG.spectra.clopenSide false, hG.spectra.clopenSide true, hG.spectra.borelPerfect, hG.spectra.borelSide_zero, hG.spectra.borelSide_one⟩

/-- **Corollary C (discarding a null set).** For the forest and the probability constructed in Theorem A let `q = gcd T₀ = gcd T₁`. On every invariant conull Borel subset all three Borel
spectra consist of multiples of `q`. There is one invariant dense conull `G_δ` on which all three are the set of all multiples of `q`, and on this set every multiple of `q` has a perfect
matching with relatively clopen instructions. The graph is that of a realization in Theorem A. -/
theorem corollaryC (hd : 3 ≤ d) {M T₀ T₁ : AddSubmonoid ℕ} (h : Admissible d M T₀ T₁) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (G : ColorGraph V (Fin (d + 1))) (ν : G.InvariantProb) (μ : Measure V),
      Realizes G ν μ d M T₀ T₁ ∧ mgcd T₀ = mgcd T₁ ∧
      (∀ (W : Set V) (hW : Invariant G W), MeasurableSet W → μ Wᶜ = 0 → (restrict G W hW).borelSide false ⊆ {k | mgcd T₀ ∣ k} ∧
        (restrict G W hW).borelSide true ⊆ {k | mgcd T₀ ∣ k} ∧ (restrict G W hW).borelPerfect ⊆ {k | mgcd T₀ ∣ k}) ∧
      ∃ (W : Set V) (hW : Invariant G W), IsGδ W ∧ Dense W ∧ μ Wᶜ = 0 ∧ (restrict G W hW).borelSide false = {k | mgcd T₀ ∣ k} ∧
        (restrict G W hW).borelSide true = {k | mgcd T₀ ∣ k} ∧ (restrict G W hW).borelPerfect = {k | mgcd T₀ ∣ k} ∧
          ∀ k, mgcd T₀ ∣ k → ∃ inst : ColorGraph.Inst W (Fin (d + 1)) k, (restrict G W hW).IsPerfect k inst ∧ IsLocallyConstant inst := by
  obtain ⟨V, i1, i2, i3, G, ν, μ, hG⟩ := exists_realization hd h
  refine ⟨V, i1, i2, i3, G, ν, μ, hG, (lemma1 (by omega) h).1, fun W hW hm h0 => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hG.conull W hW hm h0
    exact ⟨h1 false, h1 true, h2⟩
  · obtain ⟨W, hW, h1, h2, h3, h4, h5, h6⟩ := hG.common
    exact ⟨W, hW, h1, h2, h3, h6 false, h6 true, h5, fun k hk => by
      have h7 : k ∈ (restrict G W hW).clopenPerfect := by rw [h4]; exact hk
      exact h7⟩

end Paper11
