import Paper11.FillHomeo

/-!
# Paper 11: swaps (Section 4.4)

A new matching between two disjoint clopen sets `A` and `B` is given by a homeomorphism `A → B`. In Lean it is stored as one involution of the
whole space, which exchanges `A` and `B` and is the identity elsewhere. We call it a swap. It carries the charge `κ` on `A` to the charge `κ'`
on `B` if the values of corresponding clopen sets agree.
-/

namespace Paper11

open Set Function TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- An involution that exchanges `A` and `B` and fixes all other points. -/
structure IsSwap (A B : Set X) (τ : X → X) : Prop where
  cont : Continuous τ
  invol : ∀ x, τ (τ x) = x
  left : ∀ x ∈ A, τ x ∈ B
  right : ∀ x ∈ B, τ x ∈ A
  off : ∀ x, x ∉ A → x ∉ B → τ x = x

/-- The swap `τ` carries the charge `κ` on `A` to the charge `κ'`. -/
def Carries {G : Type*} [AddCommGroup G] (κ κ' : Charge X G) (A : Set X) (τ : X → X) : Prop := ∀ U ⊆ A, IsClopen U → κ' (τ ⁻¹' U) = κ U

/-- A finite clopen partition of a clopen set into nonempty cells with a local property. -/
theorem exists_clopen_partition [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] {A : Set X} (hA : IsClopen A) {p : Set X → Prop}
    (hmono : ∀ U V, U ⊆ V → p V → p U) (hloc : ∀ x ∈ A, ∃ O, IsOpen O ∧ x ∈ O ∧ p O) :
    ∃ (n : ℕ) (P : Fin n → Set X), (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ⋃ i, P i = A ∧ ∀ i, p (P i) := by
  classical
  -- a finite cover of the whole space by clopen sets inside or outside `A`
  have h1 : ∀ x, ∃ W, IsClopen W ∧ x ∈ W ∧ (W ⊆ A → p W) ∧ (W ⊆ A ∨ Disjoint W A) := fun x => by
    by_cases hx : x ∈ A
    · obtain ⟨O, h2, h3, h4⟩ := hloc x hx
      obtain ⟨W, h5, h6, h7⟩ := (isTopologicalBasis_isClopen (X := X)).mem_nhds_iff.1 ((h2.inter hA.2).mem_nhds ⟨h3, hx⟩)
      exact ⟨W, h5, h6, fun _ => hmono _ _ (h7.trans inter_subset_left) h4, Or.inl (h7.trans inter_subset_right)⟩
    · exact ⟨Aᶜ, hA.compl, hx, fun h => absurd (h hx) hx, Or.inr disjoint_compl_left⟩
  choose W hW hxW hpW hsW using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun x => (hW x).2) fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  -- the function that records the tests is locally constant, and its levels form the partition
  let f : X → t → Prop := fun x y => x ∈ W y
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h2 : ∀ y : t, ∀ᶠ x' in nhds x, f x' y = f x y := fun y => by
      by_cases h : x ∈ W y
      · filter_upwards [(hW y).2.mem_nhds h] with x' h'
        exact propext ⟨fun _ => h, fun _ => h'⟩
      · filter_upwards [(hW y).compl.2.mem_nhds h] with x' h'
        exact propext ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' h⟩
    filter_upwards [Filter.eventually_all.2 h2] with x' h'
    exact funext h'
  obtain ⟨n, P, b, h2, h3, h4, h5, h6, h7⟩ := hf.exists_levels
  have h8 : ∀ i, ∃ y : t, P i ⊆ W y := fun i => by
    obtain ⟨x, hx⟩ := h3 i
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine ⟨⟨y, hy⟩, fun x' hx' => ?_⟩
    have h9 : f x' = f x := (h6 i x' hx').trans (h6 i x hx).symm
    exact (congrFun h9 ⟨y, hy⟩).symm.mp hxy
  have h9 : ∀ i, P i ⊆ A ∨ Disjoint (P i) A := fun i => by
    obtain ⟨y, hy⟩ := h8 i
    exact (hsW y).imp hy.trans (Disjoint.mono_left hy)
  have h10 : ∀ i, P i ⊆ A → p (P i) := fun i hi => by
    obtain ⟨y, hy⟩ := h8 i
    refine hmono _ _ hy (hpW y ((hsW y).resolve_right fun h => ?_))
    obtain ⟨x, hx⟩ := h3 i
    exact disjoint_left.1 h (hy hx) (hi hx)
  let s : Finset (Fin n) := Finset.univ.filter fun i => P i ⊆ A
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hs : ∀ i, P (e i) ⊆ A := fun i => (Finset.mem_filter.1 (e i).2).2
  refine ⟨s.card, fun i => P (e i), fun i => h2 _, fun i => h3 _, fun i j hij => h4 fun h => hij (e.injective (Subtype.ext h)), ?_,
    fun i => h10 _ (hs i)⟩
  refine Subset.antisymm (iUnion_subset hs) fun x hx => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h5 ▸ mem_univ x : x ∈ ⋃ i, P i)
  have h11 : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ i, (h9 i).resolve_right fun h => disjoint_left.1 h hi hx⟩
  exact mem_iUnion.2 ⟨e.symm ⟨i, h11⟩, by simpa using hi⟩

namespace IsSwap

variable {A B A' B' : Set X} {τ τ' : X → X}

theorem preimage_eq (h : IsSwap A B τ) (U : Set X) : τ ⁻¹' U = τ '' U :=
  (image_eq_preimage_of_inverse h.invol h.invol ▸ rfl : τ '' U = τ ⁻¹' U).symm

theorem symm (h : IsSwap A B τ) : IsSwap B A τ := ⟨h.cont, h.invol, h.right, h.left, fun x h1 h2 => h.off x h2 h1⟩

theorem preimage_left (h : IsSwap A B τ) : τ ⁻¹' A = B := by
  ext x
  refine ⟨fun hx => ?_, fun hx => h.right x hx⟩
  have h1 := h.left _ hx
  rwa [h.invol] at h1

theorem preimage_right (h : IsSwap A B τ) : τ ⁻¹' B = A := h.symm.preimage_left

/-- A swap as a homeomorphism of the space. -/
def homeo (h : IsSwap A B τ) : X ≃ₜ X := ⟨⟨τ, τ, h.invol, h.invol⟩, h.cont, h.cont⟩

theorem isClopen_preimage (h : IsSwap A B τ) {U : Set X} (hU : IsClopen U) : IsClopen (τ ⁻¹' U) := hU.preimage h.cont

theorem preimage_subset (h : IsSwap A B τ) {U : Set X} (hU : U ⊆ A) : τ ⁻¹' U ⊆ B := fun x hx => by
  have h1 := h.left _ (hU hx)
  rwa [h.invol] at h1

theorem ne (h : IsSwap A B τ) (hd : Disjoint A B) {x : X} (hx : x ∈ A ∪ B) : τ x ≠ x := fun e => by
  rcases hx with hx | hx
  · exact disjoint_left.1 hd hx (e ▸ h.left x hx)
  · exact disjoint_left.1 hd (e ▸ h.right x hx) hx

theorem mem (h : IsSwap A B τ) {x : X} (hx : x ∈ A ∪ B) : τ x ∈ A ∪ B := by
  rcases hx with hx | hx
  · exact Or.inr (h.left x hx)
  · exact Or.inl (h.right x hx)

theorem id_empty : IsSwap (∅ : Set X) ∅ id := ⟨continuous_id, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ _ _ => rfl⟩

end IsSwap

section Carries

variable {G : Type*} [AddCommGroup G] {κ κ' : Charge X G} {A B : Set X} {τ : X → X}

theorem Carries.symm (h : Carries κ κ' A τ) (hτ : IsSwap A B τ) : Carries κ' κ B τ := fun U hU hUc => by
  have h1 := h (τ ⁻¹' U) (hτ.symm.preimage_subset hU) (hUc.preimage hτ.cont)
  have h2 : τ ⁻¹' (τ ⁻¹' U) = U := by ext x; simp only [mem_preimage, hτ.invol]
  rw [h2] at h1
  exact h1.symm

theorem Carries.mono {A' : Set X} (h : Carries κ κ' A τ) (hA : A' ⊆ A) : Carries κ κ' A' τ := fun U hU => h U (hU.trans hA)

end Carries

/-- A family of swaps with disjoint supports gives one swap. -/
theorem IsSwap.glue {ι : Type*} [Finite ι] {U V : ι → Set X} (hU : ∀ i, IsClopen (U i)) (hV : ∀ i, IsClopen (V i))
    (hd : Pairwise (Disjoint on fun i => U i ∪ V i)) {σ : ι → X → X} (hσ : ∀ i, IsSwap (U i) (V i) (σ i)) :
    ∃ τ, IsSwap (⋃ i, U i) (⋃ i, V i) τ ∧ ∀ i, ∀ x ∈ U i ∪ V i, τ x = σ i x := by
  classical
  let τ : X → X := fun x => if h : ∃ i, x ∈ U i ∪ V i then σ h.choose x else x
  have h1 : ∀ i, ∀ x ∈ U i ∪ V i, τ x = σ i x := fun i x hx => by
    have h2 : ∃ i, x ∈ U i ∪ V i := ⟨i, hx⟩
    have h3 : h2.choose = i := by_contra fun h => disjoint_left.1 (hd h) h2.choose_spec hx
    simp only [τ, dite_eq_left h2, h3]
  have h2 : ∀ x, (¬∃ i, x ∈ U i ∪ V i) → τ x = x := fun x hx => by simp only [τ, dite_eq_right hx]
  have h3 : ∀ i, IsClopen (U i ∪ V i) := fun i => (hU i).union (hV i)
  refine ⟨τ, ⟨?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_⟩, h1⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ∃ i, x ∈ U i ∪ V i
    · obtain ⟨i, hi⟩ := hx
      refine (hσ i).cont.continuousAt.congr ?_
      filter_upwards [(h3 i).2.mem_nhds hi] with y hy using (h1 i y hy).symm
    · refine continuousAt_id.congr ?_
      have h4 : IsOpen (⋃ i, U i ∪ V i)ᶜ := (isClosed_iUnion_of_finite fun i => (h3 i).1).isOpen_compl
      filter_upwards [h4.mem_nhds fun h => hx (mem_iUnion.1 h)] with y hy
      exact (h2 y fun h => hy (mem_iUnion.2 h)).symm
  · by_cases hx : ∃ i, x ∈ U i ∪ V i
    · obtain ⟨i, hi⟩ := hx
      rw [h1 i x hi, h1 i _ ((hσ i).mem hi), (hσ i).invol]
    · rw [h2 x hx, h2 x hx]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [h1 i x (Or.inl hi)]
    exact mem_iUnion.2 ⟨i, (hσ i).left x hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [h1 i x (Or.inr hi)]
    exact mem_iUnion.2 ⟨i, (hσ i).right x hi⟩
  · exact h2 x fun ⟨i, hi⟩ => hi.elim (fun h => hx (mem_iUnion.2 ⟨i, h⟩)) fun h => hx' (mem_iUnion.2 ⟨i, h⟩)

/-- A glued swap carries the charge if its parts do. -/
theorem Carries.glue {G : Type*} [AddCommGroup G] {κ κ' : Charge X G} {ι : Type*} [Finite ι] {U V : ι → Set X} (hU : ∀ i, IsClopen (U i))
    (hd : Pairwise (Disjoint on fun i => U i ∪ V i)) {τ : X → X} (hτ : IsSwap (⋃ i, U i) (⋃ i, V i) τ) {σ : ι → X → X}
    (hσ : ∀ i, IsSwap (U i) (V i) (σ i)) (h : ∀ i, ∀ x ∈ U i ∪ V i, τ x = σ i x) (hc : ∀ i, Carries κ κ' (U i) (σ i)) :
    Carries κ κ' (⋃ i, U i) τ := by
  classical
  have := Fintype.ofFinite ι
  intro W hW hWc
  have h1 : ∀ i, τ ⁻¹' (W ∩ U i) = σ i ⁻¹' (W ∩ U i) := fun i => by
    ext x
    have h2 : τ x ∈ U i → x ∈ U i ∪ V i := fun hx => by
      have h3 := h i _ (Or.inl hx)
      rw [hτ.invol] at h3
      rw [h3]; exact Or.inr ((hσ i).left _ hx)
    have h2' : σ i x ∈ U i → x ∈ U i ∪ V i := fun hx => by
      have h3 := (hσ i).left _ hx
      rw [(hσ i).invol] at h3
      exact Or.inr h3
    constructor
    · intro hx
      change σ i x ∈ W ∩ U i
      rw [← h i x (h2 hx.2)]; exact hx
    · intro hx
      change τ x ∈ W ∩ U i
      rw [h i x (h2' hx.2)]; exact hx
  have hd' : Pairwise (Disjoint on fun i => W ∩ U i) := fun i j hij => (hd hij).mono (fun _ hx => Or.inl hx.2) fun _ hx => Or.inl hx.2
  have h2 : W = ⋃ i, W ∩ U i := by rw [← inter_iUnion, inter_eq_left.2 hW]
  have h3 : κ' (τ ⁻¹' W) = ∑ i, κ' (τ ⁻¹' (W ∩ U i)) := by
    conv_lhs => rw [h2]
    rw [preimage_iUnion]
    exact κ'.iUnion _ (fun i => (hWc.inter (hU i)).preimage hτ.cont) fun i j hij => (hd' hij).preimage τ
  rw [h3, Finset.sum_congr rfl fun i _ => by rw [h1 i, hc i (W ∩ U i) inter_subset_right (hWc.inter (hU i))]]
  conv_rhs => rw [h2]
  exact (κ.iUnion _ (fun i => hWc.inter (hU i)) hd').symm

variable {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]

/-- The image in the space of a clopen subset of a clopen set. -/
theorem isClopen_image_val {A : Set X} (hA : IsClopen A) (U : Set A) (hU : IsClopen U) : IsClopen (Subtype.val '' U) :=
  ⟨hA.1.isClosedEmbedding_subtypeVal.isClosedMap _ hU.1, hA.2.isOpenEmbedding_subtypeVal.isOpenMap _ hU.2⟩

/-- **Rule 2 of Section 4.1 for two disjoint sets.** Disjoint clopen sets with filling pairs of equal totals have a swap that carries one pair
to the other. -/
theorem exists_swap [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] {κ κ' : Charge X (F × Γ)} {A B : Set X}
    (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B) (h : FillsOn κ A) (h' : FillsOn κ' B) (e : κ A = κ' B) :
    ∃ τ, IsSwap A B τ ∧ Carries κ κ' A τ := by
  classical
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.1.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.1.isCompact
  let κA : Charge A (F × Γ) := κ.pull Subtype.val_injective (isClopen_image_val hA)
  let κB : Charge B (F × Γ) := κ'.pull Subtype.val_injective (isClopen_image_val hB)
  have h1 : FillsOn κA univ := FillsOn.pull Subtype.val_injective continuous_subtypeVal (isClopen_image_val hA) (by simpa using h)
  have h2 : FillsOn κB univ := FillsOn.pull Subtype.val_injective continuous_subtypeVal (isClopen_image_val hB) (by simpa using h')
  obtain ⟨f, hf⟩ := h1.exists_homeo h2 (by simpa [κA, κB] using e)
  let τ : X → X := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else if hx : x ∈ B then f.symm ⟨x, hx⟩ else x
  have h3 : ∀ x (hx : x ∈ A), τ x = f ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have h4 : ∀ x (hx : x ∈ B), τ x = f.symm ⟨x, hx⟩ := fun x hx => by
    simp only [τ, dite_eq_right (disjoint_right.1 hd hx), dite_eq_left hx]
  have h5 : ∀ x, x ∉ A → x ∉ B → τ x = x := fun x hx hx' => by simp only [τ, dite_eq_right hx, dite_eq_right hx']
  have h6 : IsSwap A B τ := by
    refine ⟨?_, fun x => ?_, fun x hx => by rw [h3 x hx]; exact (f ⟨x, hx⟩).2, fun x hx => by rw [h4 x hx]; exact (f.symm ⟨x, hx⟩).2, h5⟩
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ A
      · have h7 : ContinuousOn τ A := continuousOn_iff_continuous_domRestrict.2 (by
          have h8 : A.domRestrict τ = fun a : A => (f a : X) := funext fun a => h3 a a.2
          rw [h8]; exact continuous_subtypeVal.comp f.continuous)
        exact h7.continuousAt (hA.2.mem_nhds hx)
      by_cases hx' : x ∈ B
      · have h7 : ContinuousOn τ B := continuousOn_iff_continuous_domRestrict.2 (by
          have h8 : B.domRestrict τ = fun a : B => (f.symm a : X) := funext fun a => h4 a a.2
          rw [h8]; exact continuous_subtypeVal.comp f.symm.continuous)
        exact h7.continuousAt (hB.2.mem_nhds hx')
      · refine continuousAt_id.congr ?_
        filter_upwards [hA.1.isOpen_compl.mem_nhds hx, hB.1.isOpen_compl.mem_nhds hx'] with y hy hy' using (h5 y hy hy').symm
    · by_cases hx : x ∈ A
      · rw [h3 x hx, h4 _ (f ⟨x, hx⟩).2]
        simp
      by_cases hx' : x ∈ B
      · rw [h4 x hx', h3 _ (f.symm ⟨x, hx'⟩).2]
        simp
      · rw [h5 x hx hx', h5 x hx hx']
  refine ⟨τ, h6, fun U hU hUc => ?_⟩
  have h7 : IsClopen ((Subtype.val : A → X) ⁻¹' U) := hUc.preimage continuous_subtypeVal
  have h8 := hf _ h7
  have h9 : (Subtype.val : A → X) '' (Subtype.val ⁻¹' U) = U := image_preimage_eq_of_subset (by simpa using hU)
  have h10 : (Subtype.val : B → X) '' (f '' ((Subtype.val : A → X) ⁻¹' U)) = τ ⁻¹' U := by
    rw [h6.preimage_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, h3 a a.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f ⟨x, hU hx⟩, ⟨⟨x, hU hx⟩, hx, rfl⟩, (h3 x (hU hx)).symm⟩
  rw [Charge.pull_apply, Charge.pull_apply, h9, h10] at h8
  exact h8

end Paper11
