import Paper2.Coverage
import Paper2.Eventual

/-!
# Paper 2, Sections 1.1 and 2.2. Perfect matchings on the copied graph

A Borel perfect matching can be specified either by a symmetric Borel relation
on the copied vertices or by the Borel instruction rows in Section 1.1. Here we
also derive Proposition 2 for actual instructions from the load theorem.
-/

noncomputable section

namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I} {k : ℕ}

/-- The two endpoints may have arbitrary copy indices. -/
structure IsBorelMatching [MeasurableSpace V] (G : Graph V I)
    (M : Set ((V × Fin k) × (V × Fin k))) : Prop where
  measurable : MeasurableSet M
  symm : ∀ p q, (p,q) ∈ M → (q,p) ∈ M
  edge : ∀ p q, (p,q) ∈ M → G.graph.Adj p.1 q.1
  perfect : ∀ p, ∃! q, (p,q) ∈ M

variable [Fintype I]

section Borel

variable [MeasurableSpace V] [BorelSpace V]

/-- The graph of the partner function is a symmetric Borel relation. -/
theorem IsMatching.borel [MeasurableSpace I] [MeasurableSingletonClass I]
    [SecondCountableTopology V] [T2Space V] {u : V → Instructions I k}
    (h : G.IsMatching u) (hu : Measurable u) :
    G.IsBorelMatching {z | G.partner u z.1 = z.2} := by
  refine ⟨?_, ?_, ?_, fun p => ⟨_,rfl,fun q hq => Eq.symm hq⟩⟩
  · let f : V × Fin k → I × Fin k := fun p => u p.1 p.2
    have hf : Measurable f :=
      (measurable_of_countable (fun q : Instructions I k × Fin k => q.1 q.2)).comp
        ((hu.comp measurable_fst).prodMk measurable_snd)
    have he : {z : (V × Fin k) × (V × Fin k) | G.partner u z.1 = z.2} =
        ⋃ i, {z | (f z.1).1 = i} ∩ {z | (G.turn i z.1.1, (f z.1).2) = z.2} := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hz => ⟨_,rfl,hz⟩, by rintro ⟨_,rfl,hz⟩; exact hz⟩
    rw [he]
    refine MeasurableSet.iUnion fun i =>
      ((hf.fst.comp measurable_fst) (measurableSet_singleton i)).inter ?_
    exact measurableSet_eq_fun
      (((G.turn i).continuous.measurable.comp measurable_fst.fst).prodMk
        (hf.snd.comp measurable_fst)) measurable_snd
  · intro p q he
    change G.partner u p = q at he
    subst q
    exact h.involutive p
  · intro p q he
    change G.partner u p = q at he
    subst q
    exact h.adj p

/-- For each possible instruction, its level set is the intersection of
the active color domain with a preimage of the given Borel relation. -/
theorem IsBorelMatching.instructions [MeasurableSpace I]
    {M : Set ((V × Fin k) × (V × Fin k))} (h : G.IsBorelMatching M) :
    ∃ u : V → Instructions I k, G.IsMatching u ∧ Measurable u ∧
      ∀ p q, (p,q) ∈ M ↔ G.partner u p = q := by
  have hex (x : V) (a : Fin k) : ∃ i b, x ∈ G.active i ∧ ((x,a),(G.turn i x,b)) ∈ M := by
    obtain ⟨⟨y,b⟩,hy,_⟩ := h.perfect (x,a)
    obtain ⟨i,hi,hxy⟩ := h.edge _ _ hy
    change G.turn i x = y at hxy
    exact ⟨i,b,hi,by rwa [hxy]⟩
  choose i b hi using hex
  let u : V → Instructions I k := fun x a => (i x a, b x a)
  have he (x : V) (a : Fin k) (j : I) (c : Fin k) :
      u x a = (j,c) ↔ x ∈ G.active j ∧ ((x,a),(G.turn j x,c)) ∈ M := by
    change (i x a,b x a) = _ ↔ _
    constructor
    · intro hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
      exact hi x a
    · rintro ⟨hj,hc⟩
      have hq := (h.perfect (x,a)).unique (hi x a).2 hc
      have hq2 := congrArg Prod.snd hq
      exact Prod.ext (G.unique _ _ _ (hi x a).1 hj (congrArg Prod.fst hq)) hq2
  refine ⟨u, ⟨fun x a => (hi x a).1, ?_⟩, ?_, ?_⟩
  · intro x a
    apply (he _ _ _ _).mpr
    refine ⟨G.stays _ _ (hi x a).1, ?_⟩
    rw [G.invol]
    exact h.symm _ _ (hi x a).2
  · refine measurable_pi_iff.mpr fun a => measurable_to_countable' ?_
    rintro ⟨j,c⟩
    have e : (fun x => u x a) ⁻¹' {(j,c)} =
        G.active j ∩ (fun x => ((x,a),(G.turn j x,c))) ⁻¹' M := Set.ext fun x => he x a j c
    rw [e]
    exact (G.clopen j).2.measurableSet.inter (h.measurable.preimage
      ((measurable_id.prodMk measurable_const).prodMk
        ((G.turn j).continuous.measurable.prodMk measurable_const)))
  · rintro ⟨x,a⟩ q
    exact ⟨fun hq => (h.perfect (x,a)).unique (hi x a).2 hq,
      by rintro rfl; exact (hi x a).2⟩

/-- The Borel edge spectrum in Section 1.1, expressed directly with symmetric
Borel relations and unique partners on every copy of every vertex. -/
theorem borelSpectrum_iff_relation [SecondCountableTopology V] [T2Space V]
    (G : Graph V I) (k : ℕ) :
    k ∈ G.borelSpectrum ↔ ∃ M : Set ((V × Fin k) × (V × Fin k)), G.IsBorelMatching M := by
  let : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  rw [G.borelSpectrum_iff k]
  constructor
  · rintro ⟨u,h,hu⟩
    exact ⟨_, h.borel hu⟩
  · rintro ⟨M,h⟩
    obtain ⟨u,hu,hm,_⟩ := h.instructions
    exact ⟨u,hu,hm⟩

end Borel

/-- **Proposition 2.** Eventually each side admits clopen matching instructions
covering all its copies, and a perfect matching has Baire class one instructions. -/
theorem eventual_instructions [CompactSpace V] {d : ℕ} (hd : G.Regular d) (hd' : 0 < d)
    (h : ¬HasInvariantProb G.pairs) :
    ∃ N, ∀ k ≥ N,
      (∃ u : V → PartialInstructions I k, G.Covers G.left u ∧ IsLocallyConstant u) ∧
      (∃ v : V → PartialInstructions I k, G.Covers G.leftᶜ v ∧ IsLocallyConstant v) ∧
      (∃ p : V → Instructions I k, G.IsMatching p ∧ BaireOne p) := by
  obtain ⟨N,hN⟩ := eventual_matchings hd hd' h
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨hl,hr,hp⟩ := hN k hk
  exact ⟨(offers_iff_covers G.left_isSide k).mp hl,
    (offers_iff_covers G.right_isSide k).mp hr, (G.baireSpectrum_iff k).mp hp⟩

end Paper2.Graph
