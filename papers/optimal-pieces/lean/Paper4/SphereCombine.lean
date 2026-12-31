import Paper4.Combine

/-!
# Paper 4: using the same list twice on a whole space (Lemma 3 for spheres, Section 12.3)
-/

namespace Paper4

open Set Topology

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] [TopologicalSpace Z] [ContinuousConstSMul Γ Z] {row : ι → J}
  {s : ι → Γ}

/-- An open set that contains a dense set contains almost all points. -/
theorem isMeagre_compl_of_dense {D G : Set Z} (hD : Dense D) (hG : IsOpen G) (h : D ⊆ G) : IsMeagre Gᶜ := by
  refine IsNowhereDense.isMeagre ?_
  rw [IsNowhereDense, hG.isClosed_compl.closure_eq, interior_compl, (hD.mono h).closure_eq, compl_univ]

/-- **Lemma 3 for a whole space.** Let `D` be a dense set that the motions of the list preserve. If the list gives a partition of
`D` into relatively open pieces and an arbitrary partition of the space, then it gives a partition of the space into pieces with
the property of Baire. -/
theorem combine_univ [Finite ι] [Countable J] {D : Set Z} (hD : Dense D) (hDs : ∀ i (x : Z), s i • x ∈ D ↔ x ∈ D) {C : ι → Set Z}
    (hC : IsSolution D row s C) (hCo : ∀ i, ∃ O, IsOpen O ∧ O ∩ D = C i) {C' : ι → Set Z}
    (hC' : IsSolution (univ : Set Z) row s C') : ∃ P, IsSolution (univ : Set Z) row s P ∧ ∀ i, BaireMeasurableSet (P i) := by
  classical
  choose O hO hOC using hCo
  have hDs' : ∀ i (x : Z), (s i)⁻¹ • x ∈ D ↔ x ∈ D := fun i x => by rw [← hDs i, smul_inv_smul]
  have hmem : ∀ i, ∀ x ∈ D, x ∈ O i ↔ x ∈ C i := fun i x hx => by
    rw [← hOC i]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have hdense : ∀ {U : Set Z}, IsOpen U → U.Nonempty → ∃ x ∈ U, x ∈ D := fun hU hne => by
    obtain ⟨x, hx, hx'⟩ := hD.inter_open_nonempty _ hU hne
    exact ⟨x, hx, hx'⟩
  have hOdisj : ∀ i i' x, x ∈ O i → x ∈ O i' → i = i' := by
    intro i i' x hx hx'
    obtain ⟨y, ⟨hy, hy'⟩, hyD⟩ := hdense ((hO i).inter (hO i')) ⟨x, hx, hx'⟩
    exact hC.disjoint y i i' ((hmem i y hyD).1 hy) ((hmem i' y hyD).1 hy')
  -- the images
  set I : ι → Set Z := imageSet s O with hIdef
  have hI : ∀ i, IsOpen (I i) := fun i => (hO i).preimage (continuous_const_smul _)
  have hIdisj : ∀ i i' y, row i = row i' → y ∈ I i → y ∈ I i' → i = i' := by
    intro i i' y hrow hy hy'
    obtain ⟨z, ⟨hz, hz'⟩, hzD⟩ := hdense ((hI i).inter (hI i')) ⟨y, hy, hy'⟩
    exact (hC.target (row i) z hzD).unique ⟨rfl, (hmem i _ ((hDs' i z).2 hzD)).1 hz⟩
      ⟨hrow.symm, (hmem i' _ ((hDs' i' z).2 hzD)).1 hz'⟩
  -- the exceptional set
  have hD₁ : IsMeagre (⋃ i, O i)ᶜ := by
    refine isMeagre_compl_of_dense hD (isOpen_iUnion hO) fun x hx => ?_
    obtain ⟨i, hi⟩ := hC.cover x hx
    exact mem_iUnion.2 ⟨i, (hmem i x hx).2 hi⟩
  have hD₂ : ∀ j, IsMeagre (⋃ i ∈ {i | row i = j}, I i)ᶜ := fun j => by
    refine isMeagre_compl_of_dense hD (isOpen_biUnion fun i _ => hI i) fun x hx => ?_
    obtain ⟨i, ⟨hi, hi'⟩, _⟩ := hC.target j x hx
    exact mem_iUnion₂.2 ⟨i, hi, (hmem i _ ((hDs' i x).2 hx)).2 hi'⟩
  set N : Set Z := (⋃ i, O i)ᶜ ∪ ⋃ j : J, (⋃ i ∈ {i | row i = j}, I i)ᶜ with hNdef
  have hN : IsMeagre N := hD₁.union (isMeagre_iUnion hD₂)
  have hcountι : Countable ι := Finite.to_countable
  have hZ : IsMeagre (spread s N) := isMeagre_spread s hN
  have hOc : ∀ x ∈ (univ : Set Z), x ∉ spread s N → ∃ i, x ∈ O i := fun x _ hxZ => by
    by_contra h3
    exact hxZ (subset_spread s N (mem_union_left _ fun h5 => h3 (mem_iUnion.1 h5)))
  have hIc : ∀ j, ∀ y ∈ (univ : Set Z), y ∉ spread s N → ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ O i := fun j y _ hyZ => by
    by_contra h3
    refine hyZ (subset_spread s N (mem_union_right _ (mem_iUnion.2 ⟨j, fun h5 => h3 ?_⟩)))
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 h5
    exact ⟨i, hi, hi'⟩
  refine ⟨_, hC'.patch (O := O) (smul_mem_spread s N) (fun i => subset_univ _) hOdisj (fun i x _ => mem_univ _) hIdisj hOc hIc,
    fun i => ?_⟩
  exact ((hO i).baireMeasurableSet.diff hZ.baireMeasurableSet).union (hZ.mono inter_subset_right).baireMeasurableSet

/-- **From a dense set to the whole space** (after Theorem 17). Let `D` be a dense set that the motions of the list preserve, and let
the list give a partition of `D` into relatively clopen pieces `C i`. The interiors of the closures of the pieces are disjoint open
sets that meet `D` in the pieces, and their union is dense. The same holds for their images in every copy. -/
theorem open_decomposition {D : Set Z} (hD : Dense D) (hDs : ∀ i (x : Z), s i • x ∈ D ↔ x ∈ D) {C : ι → Set Z}
    (hC : IsSolution D row s C) (hCo : ∀ i, IsClopen ((↑) ⁻¹' C i : Set D)) :
    (∀ i, IsOpen (interior (closure (C i))) ∧ interior (closure (C i)) ∩ D = C i) ∧
      (∀ i i' x, x ∈ interior (closure (C i)) → x ∈ interior (closure (C i')) → i = i') ∧ Dense (⋃ i, interior (closure (C i))) ∧
      (∀ i i' y, row i = row i' → (s i)⁻¹ • y ∈ interior (closure (C i)) → (s i')⁻¹ • y ∈ interior (closure (C i')) → i = i') ∧
      ∀ j, Dense {y | ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ interior (closure (C i))} := by
  have hDs' : ∀ i (x : Z), (s i)⁻¹ • x ∈ D ↔ x ∈ D := fun i x => by rw [← hDs i, smul_inv_smul]
  have hdense : ∀ {U : Set Z}, IsOpen U → U.Nonempty → ∃ x ∈ U, x ∈ D := fun hU hne => by
    obtain ⟨x, hx, hx'⟩ := hD.inter_open_nonempty _ hU hne
    exact ⟨x, hx, hx'⟩
  have hW : ∀ i, interior (closure (C i)) ∩ D = C i := by
    intro i
    have hsub : C i ⊆ D := hC.subset i
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨?_, hsub hx⟩
    · obtain ⟨F, hF, hF'⟩ := isClosed_induced_iff.1 (hCo i).1
      have h1 : C i ⊆ F := fun z hz => by
        have h2 : (⟨z, hsub hz⟩ : D) ∈ ((↑) ⁻¹' F : Set D) := by rw [hF']; exact hz
        exact h2
      have h2 : (⟨x, hx.2⟩ : D) ∈ ((↑) ⁻¹' F : Set D) := closure_minimal h1 hF (interior_subset hx.1)
      rw [hF'] at h2
      exact h2
    · obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (hCo i).2
      have h1 : O ∩ D ⊆ C i := fun z hz => by
        have h2 : (⟨z, hz.2⟩ : D) ∈ ((↑) ⁻¹' O : Set D) := hz.1
        rw [hO'] at h2
        exact h2
      have h2 : O ⊆ closure (C i) := (hD.open_subset_closure_inter hO).trans (closure_mono h1)
      have h3 : (⟨x, hsub hx⟩ : D) ∈ ((↑) ⁻¹' O : Set D) := by rw [hO']; exact hx
      exact interior_maximal h2 hO h3
  have hmem : ∀ i, ∀ x ∈ D, x ∈ interior (closure (C i)) → x ∈ C i := fun i x hx h => by
    rw [← hW i]
    exact ⟨h, hx⟩
  have hsub : ∀ i, C i ⊆ interior (closure (C i)) := fun i x hx => by
    have h1 : x ∈ interior (closure (C i)) ∩ D := by rw [hW i]; exact hx
    exact h1.1
  refine ⟨fun i => ⟨isOpen_interior, hW i⟩, fun i i' x hx hx' => ?_, hD.mono fun x hx => ?_, fun i i' y hrow hy hy' => ?_,
    fun j => hD.mono fun y hy => ?_⟩
  · obtain ⟨y, ⟨hy, hy'⟩, hyD⟩ := hdense (isOpen_interior.inter isOpen_interior) ⟨x, hx, hx'⟩
    exact hC.disjoint y i i' (hmem i y hyD hy) (hmem i' y hyD hy')
  · obtain ⟨i, hi⟩ := hC.cover x hx
    exact mem_iUnion.2 ⟨i, hsub i hi⟩
  · have hI : ∀ i, IsOpen {y : Z | (s i)⁻¹ • y ∈ interior (closure (C i))} := fun i =>
      isOpen_interior.preimage (continuous_const_smul _)
    obtain ⟨z, ⟨hz, hz'⟩, hzD⟩ := hdense ((hI i).inter (hI i')) ⟨y, hy, hy'⟩
    exact (hC.target (row i) z hzD).unique ⟨rfl, hmem i _ ((hDs' i z).2 hzD) hz⟩ ⟨hrow.symm, hmem i' _ ((hDs' i' z).2 hzD) hz'⟩
  · obtain ⟨i, ⟨hi, hi'⟩, _⟩ := hC.target j y hy
    exact ⟨i, hi, hsub i hi'⟩

end Paper4
