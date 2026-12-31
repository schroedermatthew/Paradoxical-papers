import Paper1.TheoremB
import Paper1.TheoremCb

/-!
# Paper 1: the first proof of Theorem B, when every test has a margin (Section 7.3)
-/

namespace Paper1

open Topology MeasureTheory

variable {V : Type*}

/-- **Theorem B for `t₀ = 1` from the presentation by involutions**, by applying Theorem C(b) in the
auxiliary topology to the requests of Section 7.2. -/
theorem first_proof_of_presentation [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {G : SimpleGraph V} {τ : ℕ → V → V} (hτ : IsPresentation G τ)
    (hlf : ∀ v, {w | G.Adj v w}.Finite) {e : ℝ} (he : 0 < e) (hT : T G e 1) {ι : Type*}
    [Countable ι] (top : ι → TopologicalSpace V) (hP : ∀ i, @PolishSpace V (top i))
    (hB : ∀ i, @BorelSpace V (top i) _) {D : Set V} (hD : D.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ (∀ v ∈ Y, ∀ i, τ i v ∈ Y) ∧
      (∀ d ∈ D, ∀ v, G.Reachable d v → v ∈ Y) ∧ (∀ i, Y ∈ @residual V (top i)) ∧
      ∃ M, IsBorelPerfectMatching G Y M := by
  haveI : Countable D := hD
  obtain ⟨O, hO, hclaim⟩ := hτ.exists_invariant top hP hB D
  -- the ideals of Section 7.2: one for each topology, test set and word, one for each point
  let 𝓘 : (ι × ℕ × List ℕ) ⊕ (D × List ℕ) → Set (Set V) := fun r =>
    Sum.elim (fun p => {E | @IsMeagre V (top p.1) (O p.1 p.2.1 ∩ word τ p.2.2 ⁻¹' E)})
      (fun p => {E | word τ p.2 p.1 ∉ E}) r
  have h𝓘 : ∀ r, IsSigmaIdeal (𝓘 r) := by
    rintro (⟨i, n, w⟩ | ⟨d, w⟩)
    · letI := top i
      refine ⟨?_, fun {A B} hAB hB => ?_, fun A hA => ?_⟩
      · change IsMeagre (O i n ∩ word τ w ⁻¹' ∅)
        rw [Set.preimage_empty, Set.inter_empty]
        exact IsMeagre.empty
      · exact IsMeagre.mono (Set.inter_subset_inter_right _ (Set.preimage_mono hAB)) hB
      · change IsMeagre (O i n ∩ word τ w ⁻¹' ⋃ k, A k)
        rw [Set.preimage_iUnion, Set.inter_iUnion]
        exact isMeagre_iUnion hA
    · refine ⟨fun h => h, fun {A B} hAB hB hA => hB (hAB hA), fun A hA h => ?_⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      exact hA n hn
  have huniv : ∀ r, (Set.univ : Set V) ∉ 𝓘 r := by
    rintro (⟨i, n, w⟩ | ⟨d, w⟩) h
    · refine hO i n ?_
      have h : @IsMeagre V (top i) (O i n ∩ word τ w ⁻¹' Set.univ) := h
      rwa [Set.preimage_univ, Set.inter_univ] at h
    · exact h (Set.mem_univ _)
  -- Theorem C(b) in the auxiliary topology, with `L_j = V`. A second-countable space is Lindelöf
  obtain ⟨tp, hcont, hsc, hT2, hbase, _, hopen, hLS, hgr⟩ :=
    exists_involution_labels hτ hlf (𝓤 := ∅) Set.countable_empty fun b hb => hb.elim
  letI := tp
  haveI := hsc
  haveI := hT2
  obtain ⟨U, hU, _, hUI, ⟨Q, hQ⟩, _⟩ := theoremC_b hbase (hτ.label hcont) (fun _ _ hx => hx.1) hLS he
    (by rw [hgr]; exact hT) (κ := Empty) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) 𝓘 h𝓘
    (fun _ => Set.univ) (fun _ => inferInstance) huniv
  -- the claim of Section 7.2 for `A = U`
  obtain ⟨Y, hYU, hYm, hYτ, hYD, hYres⟩ := hclaim U (hopen U hU)
    (fun i n w => hUI (Sum.inl (i, n, w)))
    fun d hd w => by_contra fun h => hUI (Sum.inr (⟨d, hd⟩, w)) h
  exact ⟨Y, hYm, hYτ, hYD, hYres, hτ.exists_borelPerfectMatching hcont hopen hU hYm hYτ hYU hQ⟩

/-- **The first proof of Theorem B** (Section 7.3), for graphs with a positive Tutte margin. -/
theorem theoremB_first_proof [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite)
    {e : ℝ} (he : 0 < e) (hT : T G e 1) {𝒯 : Set (TopologicalSpace V)} (h𝒯 : 𝒯.Countable)
    (hP : ∀ t ∈ 𝒯, @PolishSpace V t) (hB : ∀ t ∈ 𝒯, @BorelSpace V t _)
    {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ IsInvariant G Y ∧ (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧
      (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧ ∃ M, IsBorelPerfectMatching G Y M := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, MeasurableSet.empty, isInvariant_iff.2 fun v => (hV.false v).elim,
      fun c _ v => (hV.false v).elim, fun t _ => ?_, ∅, MeasurableSet.empty,
      fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
    rw [Set.eq_empty_of_isEmpty (∅ᶜ : Set V)]
    exact @IsMeagre.empty V t
  obtain ⟨τ, hτ⟩ := exists_presentation hG hlf
  haveI : Countable 𝒯 := h𝒯
  obtain ⟨Y, hYm, hYτ, hYD, hYr, hM⟩ := first_proof_of_presentation hτ hlf he hT
    (fun t : 𝒯 => t.1) (fun t => hP t.1 t.2) (fun t => hB t.1 t.2)
    (h𝒞.image fun c => c.nonempty_supp.some)
  refine ⟨Y, hYm, isInvariant_iff.2 fun v w hvw hv => ?_, fun c hc v hv => ?_, fun t ht => ?_, hM⟩
  · obtain ⟨_, i, rfl⟩ := (hτ.adj _ _).1 hvw
    exact hYτ v hv i
  · refine hYD _ (Set.mem_image_of_mem _ hc) v (SimpleGraph.ConnectedComponent.exact ?_)
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 c.nonempty_supp.some_mem).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hv).symm
  · letI := t
    change Yᶜᶜ ∈ residual V
    rw [compl_compl]
    exact hYr ⟨t, ht⟩

end Paper1
