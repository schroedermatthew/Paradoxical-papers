import Paper11.ConullSet
import Paper11.Restrict

/-!
# Paper 11: the spectrum on a conull set (Section 13.3)

On every invariant conull Borel set the Borel counts are multiples of `q`, when every almost everywhere perfect Borel load has a multiple of `q` as its count. On the common set all
multiples of `q` occur with relatively clopen instructions, when there are loads that are perfect and locally constant outside a closed null set.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 Topology

variable {I X C : Type} [Fintype I] [Fintype C] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {M : Sys I X} (Q : Paint M C) (hM : M.Top) (hF : M.Forest)
  {μ : Measure X} [IsFiniteMeasure μ]

open Classical in
/-- **The Borel counts on an invariant conull set** (Corollary C, first part). -/
theorem borel_restrict_dvd (h : Preserved M Q.side μ) {d : ℕ} (hd : 0 < d) (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) {q : ℕ}
    (hq : ∀ k (f : I → X → ℕ), IsLoad M f → (∀ i x, f i x ≤ k) → (∀ i, Measurable (f i)) → (∀ᵐ x ∂μ, ∑ i, f i x = k) → q ∣ k) {W : Set X}
    (hW : Invariant (Q.graph hM hF) W) (hm : MeasurableSet W) (h0 : μ Wᶜ = 0) :
    (∀ s, (restrict (Q.graph hM hF) W hW).borelSide s ⊆ {k | q ∣ k}) ∧ (restrict (Q.graph hM hF) W hW).borelPerfect ⊆ {k | q ∣ k} := by
  have h1 : ∀ s, (restrict (Q.graph hM hF) W hW).borelSide s ⊆ {k | q ∣ k} := fun s k hk => by
    obtain ⟨f, h2, h3, h4, h5, h6⟩ := Q.load_of_restrict hM hF hW hm hk
    have h7 : ∀ᵐ x ∂μ, x ∈ W := mem_ae_iff.2 h0
    exact hq k f h2 h3 h4 (h.ae_total_of_ae hd hdeg h2 h3 h4 (h7.mono h5) (h7.mono h6))
  exact ⟨h1, (ColorGraph.borelPerfect_subset_borelSide _ false).trans (h1 false)⟩

/-- An invariant set of the edges is an invariant set of the graph. -/
theorem invariant_of_edges {W : Set X} (hW : ∀ i x, M.t i x ∈ W ↔ x ∈ W) : Invariant (Q.graph hM hF) W := by
  rintro c x ⟨i, hi⟩ hx
  rw [show (Q.graph hM hF).turn c x = M.t i x from by obtain ⟨h1, rfl⟩ := hi; exact Q.turn_eq hM hF h1]
  exact (hW i x).2 hx

open Classical in
/-- **Corollary C** for a system of named edges. There is one invariant dense conull `G_δ` on which the three Borel spectra are the multiples of `q`, and there each multiple of `q` has a
perfect matching with relatively clopen instructions. -/
theorem corollaryC_core (h : Preserved M Q.side μ) (hpos : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0) {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) {q : ℕ}
    (hq : ∀ k (f : I → X → ℕ), IsLoad M f → (∀ i x, f i x ≤ k) → (∀ i, Measurable (f i)) → (∀ᵐ x ∂μ, ∑ i, f i x = k) → q ∣ k) {A : Set X} (hA : IsClosed A)
    (h0 : μ A = 0) (hload : ∀ k, q ∣ k → ∃ f : I → X → ℕ, IsLoad M f ∧ (∀ x ∉ A, ∑ i, f i x = k) ∧ ∀ i, RelLC Aᶜ (f i)) :
    ∃ (W : Set X) (hW : Invariant (Q.graph hM hF) W), IsGδ W ∧ Dense W ∧ μ Wᶜ = 0 ∧ (restrict (Q.graph hM hF) W hW).clopenPerfect = {k | q ∣ k} ∧
      (restrict (Q.graph hM hF) W hW).borelPerfect = {k | q ∣ k} ∧ ∀ s, (restrict (Q.graph hM hF) W hW).borelSide s = {k | q ∣ k} := by
  obtain ⟨-, h2, h3, h4, h5⟩ := common_set h hpos hA h0
  let W : Set X := (saturation M A)ᶜ
  have hW : Invariant (Q.graph hM hF) W := invariant_of_edges Q hM hF h5
  have hWA : W ⊆ Aᶜ := compl_subset_compl.2 (subset_saturation A)
  have h6 : μ Wᶜ = 0 := by rw [compl_compl]; exact h2
  obtain ⟨h7, h8⟩ := borel_restrict_dvd Q hM hF h hd hdeg hq hW h3.measurableSet h6
  let G := restrict (Q.graph hM hF) W hW
  have h9 : {k | q ∣ k} ⊆ G.clopenPerfect := fun k hk => by
    obtain ⟨f, h10, h11, h12⟩ := hload k hk
    exact Q.clopen_restrict hM hF hW h10 (fun x hx => h11 x (hWA hx)) fun i => (h12 i).mono hWA
  have h10 : G.clopenPerfect ⊆ G.borelPerfect := G.clopenPerfect_subset_bairePerfect.trans G.bairePerfect_subset_borelPerfect
  exact ⟨W, hW, h3, h4, h6, Subset.antisymm (h10.trans h8) h9, Subset.antisymm h8 (h9.trans h10),
    fun s => Subset.antisymm (h7 s) ((h9.trans h10).trans (G.borelPerfect_subset_borelSide s))⟩

end Paper11
