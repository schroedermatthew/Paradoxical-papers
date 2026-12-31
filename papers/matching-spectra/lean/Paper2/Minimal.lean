import Paper2.Embeddings

noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I]
  {G : Graph V I} {A B P D : Set V}

theorem finite_cover (U : V → Set V) (hu : ∀ x, IsClopen (U x))
    (he : ∀ x, G.Embeds (stack (U x) 1) (stack B 1))
    (s : Finset V) :
    IsClopen (⋃ x ∈ s, U x) ∧ G.Embeds (stack (⋃ x ∈ s, U x) 1) (stack B s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : stack (∅ : Set V) 1 = 0 := by ext; simp [stack]
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Finset.card_empty,
      stack_zero,h]
    exact ⟨isClopen_empty,(Route.refl (IsLocallyConstant.const 0)).embeds⟩
  | @insert x s hx ih =>
    rw [Finset.set_biUnion_insert,Finset.card_insert_of_notMem hx,Nat.add_comm,stack_add]
    have hc := (hu x).union ih.1
    refine ⟨hc,(G.embeds_of_le (stack_lc hc 1)
      ((stack_lc (hu x) 1).add (stack_lc ih.1 1)) ?_).trans ((he x).add ih.2)⟩
    intro y
    by_cases hy : y ∈ U x <;> by_cases hz : y ∈ ⋃ a ∈ s, U a <;>
      simp [stack,hy,hz]

theorem Minimal.copies [CompactSpace V] (h : G.Minimal) (hb : IsClopen B)
    (hn : B.Nonempty) : ∃ n, G.Embeds (stack Set.univ 1) (stack B n) := by
  have ht (x : V) : ∃ A, IsClopen A ∧ x ∈ A ∧ G.Embeds (stack A 1) (stack B 1) := by
    obtain ⟨y,hr,hy⟩ := (h x).exists_mem_open hb.2 hn
    exact reachable_embeds hr hb hy
  choose U hu hx he using ht
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hu x).2)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have e := (finite_cover U hu he s).2
  rw [Set.univ_subset_iff.mp hs] at e
  exact ⟨_,e⟩

theorem iterate_absorption (hd : IsClopen D)
    (h : G.Route (stack P 1) (stack P 1 + stack D 1)) (n : ℕ) :
    G.Route (stack P 1) (stack P 1 + stack D n) := by
  induction n with
  | zero => simpa using Route.refl (G := G) h.lc.1
  | succ n ih =>
    rw [Nat.add_comm,stack_add,← add_assoc]
    exact ih.trans (h.add (.refl (stack_lc hd n)))

/-- The compression argument of §8.3. The two sides may use different
copies of the absorbing clopen. -/
theorem Minimal.infinite_side [CompactSpace V] (h : G.Minimal) (ha : IsClopen A)
    (hd : IsClopen D) (hn : D.Nonempty)
    (hr : G.Route (stack P 1) (stack P 1 + stack D 1))
    (hp : G.Embeds (stack P 1) (stack A 1)) : G.ProperlyInfinite A := by
  obtain ⟨n,he⟩ := h.copies hd hn
  have hf := (G.embeds_of_subset ha isClopen_univ (Set.subset_univ A) 1).trans he
  have hg := hf.add hf
  rw [← stack_add,← stack_add] at hg
  have hu := iterate_absorption hd hr (n+n)
  have hs := G.embeds_of_le (stack_lc hd (n+n)) hu.lc.2
    (le_add_self : stack D (n+n) ≤ stack P 1 + stack D (n+n))
  obtain ⟨_,E,ht⟩ := hg.trans (hs.trans (hu.symm.embeds.trans hp))
  exact ⟨E,ht.symm⟩

theorem Minimal.word_formula [CompactSpace V] {d : ℕ} (h : G.Minimal)
    (hd : G.Regular d) (hd' : 0 < d) (hc : IsClopen D) (hn : D.Nonempty)
    (hr : G.Route (stack P 1) (stack P 1 + stack D 1))
    (hl : G.Embeds (stack P 1) (stack G.left 1))
    (hu : G.Embeds (stack P 1) (stack G.leftᶜ 1)) (k : ℕ) :
    k ∈ G.wordSpectrum ↔ Nat.setGcd (G.clopenSpectrum : Set ℕ) ∣ k :=
  word_iff hd hd' (h.infinite_side G.left_clopen hc hn hr hl)
    (h.infinite_side G.left_clopen.compl hc hn hr hu) k

end Paper2.Graph
