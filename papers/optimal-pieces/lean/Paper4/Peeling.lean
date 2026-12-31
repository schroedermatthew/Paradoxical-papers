import Paper4.Glue
import Paper4.ClopenHall

/-!
# Paper 4: forced choices (Section 7, Lemma 9)

The graph has the points of `S` as sources and the points of the sets `T j` as targets of row `j`. At each stage a remaining
target takes its unique label leading to an unused source, if there is exactly one such label.
All these tests are clopen when the labels, `S` and the sets `T j` are, so the forced pairs form clopen pieces.
-/

namespace Paper4

open scoped Classical

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z]

section Stages

variable (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ)

/-- The sources used by a family of pieces. -/
def used (P : ι → Set Z) : Set Z := {x | ∃ i, x ∈ P i}

/-- The targets reached by a family of pieces. -/
def done (P : ι → Set Z) (j : J) : Set Z := {y | ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ P i}

/-- One stage. A target takes the unique label leading to an unused source. -/
def force (P : ι → Set Z) (i : ι) : Set Z :=
  P i ∪ {x | x ∈ S ∧ s i • x ∈ T (row i) ∧ x ∉ used P ∧ s i • x ∉ done row s P (row i) ∧
    ∀ i', row i' = row i → i' ≠ i → (s i')⁻¹ • s i • x ∈ S → (s i')⁻¹ • s i • x ∈ used P}

/-- The pieces after `k` stages. -/
def forced : ℕ → ι → Set Z
  | 0 => fun _ => ∅
  | k + 1 => force S T row s (forced k)

end Stages

variable {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ}

section Finite

variable [Fintype ι]

/-- The sources of a target. -/
noncomputable def srcs (S : Set Z) (row : ι → J) (s : ι → Γ) (q : J × Z) : Finset Z :=
  (Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ S).image fun i => (s i)⁻¹ • q.2

/-- The sources of a finite set of targets. -/
noncomputable def nbhd (S : Set Z) (row : ι → J) (s : ι → Γ) (E : Finset (J × Z)) : Finset Z := E.biUnion (srcs S row s)

/-- The number of labels that lead from a target to a set of sources. -/
noncomputable def degIn (row : ι → J) (s : ι → Γ) (X : Finset Z) (q : J × Z) : ℕ :=
  (Finset.univ.filter fun i => row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ X).card

theorem mem_srcs {q : J × Z} {x : Z} : x ∈ srcs S row s q ↔ ∃ i, row i = q.1 ∧ x ∈ S ∧ (s i)⁻¹ • q.2 = x := by
  simp only [srcs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, ⟨h1, h2⟩, rfl⟩

theorem mem_nbhd {E : Finset (J × Z)} {x : Z} : x ∈ nbhd S row s E ↔ ∃ q ∈ E, x ∈ srcs S row s q := by
  simp [nbhd]

theorem nbhd_union (E E' : Finset (J × Z)) : nbhd S row s (E ∪ E') = nbhd S row s E ∪ nbhd S row s E' :=
  Finset.union_biUnion

theorem nbhd_mono {E E' : Finset (J × Z)} (h : E ⊆ E') : nbhd S row s E ⊆ nbhd S row s E' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A finite set of targets that is not the union of two nonempty parts without common sources. -/
def Indecomposable (S : Set Z) (row : ι → J) (s : ι → Γ) (E : Finset (J × Z)) : Prop :=
  ∀ E₁ E₂ : Finset (J × Z), E₁ ∪ E₂ = E → E₁.Nonempty → E₂.Nonempty → Disjoint E₁ E₂ →
    ¬Disjoint (nbhd S row s E₁) (nbhd S row s E₂)

/-- The graph on a finite set of targets and their sources has no cycle, expressed by numbers of edges. -/
def IsForest (S : Set Z) (row : ι → J) (s : ι → Γ) (E : Finset (J × Z)) : Prop :=
  ∀ E₀ ⊆ E, E₀.Nonempty → ∀ X₀ ⊆ nbhd S row s E, ∑ q ∈ E₀, degIn row s X₀ q < E₀.card + X₀.card

end Finite

theorem force_mono {P : ι → Set Z} (i : ι) : P i ⊆ force S T row s P i := fun _ h => Or.inl h

theorem used_force_mono {P : ι → Set Z} : used P ⊆ used (force S T row s P) := fun _ ⟨i, hi⟩ => ⟨i, Or.inl hi⟩

theorem done_force_mono {P : ι → Set Z} (j : J) : done row s P j ⊆ done row s (force S T row s P) j :=
  fun _ ⟨i, hi, hi'⟩ => ⟨i, hi, Or.inl hi'⟩

theorem forced_subset (k : ℕ) (i : ι) {x : Z} (hx : x ∈ forced S T row s k i) : x ∈ S ∧ s i • x ∈ T (row i) := by
  induction k with
  | zero => exact absurd hx (Set.notMem_empty x)
  | succ k ih =>
    rcases hx with hx | hx
    · exact ih hx
    · exact ⟨hx.1, hx.2.1⟩

/-- All sources of a finished target are used. -/
theorem used_of_done (k : ℕ) {i i' : ι} {x : Z} (hx : x ∈ forced S T row s k i) (hi : row i' = row i)
    (hS : (s i')⁻¹ • s i • x ∈ S) : (s i')⁻¹ • s i • x ∈ used (forced S T row s k) := by
  induction k with
  | zero => exact absurd hx (Set.notMem_empty x)
  | succ k ih =>
    rcases hx with hx | hx
    · exact used_force_mono (ih hx)
    · by_cases h : i' = i
      · subst h
        rw [inv_smul_smul]
        exact ⟨i', Or.inr hx⟩
      · exact used_force_mono (hx.2.2.2.2 i' hi h hS)

section Closed

variable [Fintype ι]

/-- A finite set of finished targets that contains the target of each of its sources. -/
def Closed (S : Set Z) (row : ι → J) (s : ι → Γ) (P : ι → Set Z) (D : Finset (J × Z)) : Prop :=
  (∀ q ∈ D, q.2 ∈ done row s P q.1) ∧ ∀ x ∈ nbhd S row s D, ∃ i, x ∈ P i ∧ (row i, s i • x) ∈ D

theorem Closed.union {P : ι → Set Z} {D D' : Finset (J × Z)} (h : Closed S row s P D) (h' : Closed S row s P D') :
    Closed S row s P (D ∪ D') := by
  constructor
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact h.1 q hq
    · exact h'.1 q hq
  · intro x hx
    rw [nbhd_union, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨i, hi, hi'⟩ := h.2 x hx
      exact ⟨i, hi, Finset.mem_union_left _ hi'⟩
    · obtain ⟨i, hi, hi'⟩ := h'.2 x hx
      exact ⟨i, hi, Finset.mem_union_right _ hi'⟩

/-- Closed sets have as many sources as targets. -/
theorem Closed.card {P : ι → Set Z} {D : Finset (J × Z)} (h : Closed S row s P D)
    (hP : IsRowMatching (used P) (done row s P) row s P) (hPS : ∀ i, P i ⊆ S) : (nbhd S row s D).card = D.card := by
  choose f hf hf' using h.2
  refine Finset.card_bij (fun x hx => (row (f x hx), s (f x hx) • x)) (fun x hx => hf' x hx) ?_ ?_
  · intro x hx x' hx' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h1 : s (f x hx) • x ∈ done row s P (row (f x hx)) := ⟨f x hx, rfl, by rw [inv_smul_smul]; exact hf x hx⟩
    have h2 : f x hx = f x' hx' := (hP.target _ _ h1).unique ⟨rfl, by rw [inv_smul_smul]; exact hf x hx⟩
      ⟨e1.symm, by rw [e2, inv_smul_smul]; exact hf x' hx'⟩
    rw [h2] at e2
    exact smul_left_cancel _ e2
  · rintro ⟨j, y⟩ hq
    obtain ⟨i, hi, hi'⟩ := h.1 _ hq
    have h1 : (s i)⁻¹ • y ∈ nbhd S row s D := mem_nbhd.2 ⟨_, hq, mem_srcs.2 ⟨i, hi, hPS i hi', rfl⟩⟩
    have h2 : f _ h1 = i := (hP.source _ ⟨i, hi'⟩).unique (hf _ h1) hi'
    refine ⟨_, h1, ?_⟩
    rw [h2, smul_inv_smul, hi]

/-- Every finite set of used sources is contained in the neighborhood of a closed set. -/
theorem exists_closed (k : ℕ) (X₀ : Finset Z) (hX : ∀ x ∈ X₀, x ∈ used (forced S T row s k)) :
    ∃ D, Closed S row s (forced S T row s k) D ∧ X₀ ⊆ nbhd S row s D := by
  induction k generalizing X₀ with
  | zero =>
    have h1 : X₀ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i, hi⟩ := hX x hx
      exact hi
    subst h1
    exact ⟨∅, ⟨fun q hq => absurd hq (Finset.notMem_empty q), fun x hx => by simp [nbhd] at hx⟩, Finset.empty_subset _⟩
  | succ k ih =>
    have hmono : ∀ {D}, Closed S row s (forced S T row s k) D → Closed S row s (forced S T row s (k + 1)) D :=
      fun h => ⟨fun q hq => done_force_mono _ (h.1 q hq), fun x hx => by
        obtain ⟨i, hi, hi'⟩ := h.2 x hx
        exact ⟨i, Or.inl hi, hi'⟩⟩
    induction X₀ using Finset.induction_on with
    | empty => exact ⟨∅, ⟨fun q hq => absurd hq (Finset.notMem_empty q), fun x hx => by simp [nbhd] at hx⟩, Finset.empty_subset _⟩
    | insert x X₁ _ ihX =>
      obtain ⟨D₁, hD₁, hXD₁⟩ := ihX fun z hz => hX z (Finset.mem_insert_of_mem hz)
      suffices h1 : ∃ D, Closed S row s (forced S T row s (k + 1)) D ∧ x ∈ nbhd S row s D by
        obtain ⟨D₂, hD₂, hxD₂⟩ := h1
        refine ⟨D₂ ∪ D₁, hD₂.union hD₁, ?_⟩
        rw [nbhd_union]
        exact Finset.insert_subset (Finset.mem_union_left _ hxD₂) (hXD₁.trans Finset.subset_union_right)
      obtain ⟨i, hi⟩ := hX x (Finset.mem_insert_self x X₁)
      rcases hi with hi | hi
      · obtain ⟨D, hD, hxD⟩ := ih {x} fun z hz => by
          rw [Finset.mem_singleton.1 hz]
          exact ⟨i, hi⟩
        exact ⟨D, hmono hD, hxD (Finset.mem_singleton_self x)⟩
      · -- a new target, whose other sources were used before
        let q : J × Z := (row i, s i • x)
        have hxq : x ∈ srcs S row s q := mem_srcs.2 ⟨i, rfl, hi.1, inv_smul_smul _ _⟩
        obtain ⟨D, hD, hxD⟩ := ih ((srcs S row s q).erase x) fun z hz => by
          obtain ⟨hz1, hz2⟩ := Finset.mem_erase.1 hz
          obtain ⟨i', hi', hzS, rfl⟩ := mem_srcs.1 hz2
          refine hi.2.2.2.2 i' hi' (fun e => hz1 ?_) hzS
          rw [e]
          exact inv_smul_smul _ _
        have hnb : nbhd S row s (insert q D) = srcs S row s q ∪ nbhd S row s D := by
          rw [Finset.insert_eq, nbhd_union]
          simp [nbhd]
        refine ⟨insert q D, ⟨fun q' hq' => ?_, fun z hz => ?_⟩, by rw [hnb]; exact Finset.mem_union_left _ hxq⟩
        · rcases Finset.mem_insert.1 hq' with rfl | hq'
          · exact ⟨i, rfl, Or.inr (by rw [inv_smul_smul]; exact hi)⟩
          · exact (hmono hD).1 q' hq'
        · by_cases hzx : z = x
          · subst hzx
            exact ⟨i, Or.inr hi, Finset.mem_insert_self _ _⟩
          · have h1 : z ∈ nbhd S row s D := by
              rw [hnb, Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact hxD (Finset.mem_erase.2 ⟨hzx, hz⟩)
              · exact hz
            obtain ⟨i', hi', hi''⟩ := (hmono hD).2 z h1
            exact ⟨i', hi', Finset.mem_insert_of_mem hi''⟩

end Closed

section Hall

variable [Fintype ι]

/-- Hall's inequality for all finite sets of targets. -/
def HallTargets (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) : Prop :=
  ∀ E : Finset (J × Z), (∀ q ∈ E, q.2 ∈ T q.1) → E.card ≤ (nbhd S row s E).card

theorem done_subset (k : ℕ) (j : J) {y : Z} (hy : y ∈ done row s (forced S T row s k) j) : y ∈ T j := by
  obtain ⟨i, rfl, hi⟩ := hy
  have h1 := (forced_subset k i hi).2
  rwa [smul_inv_smul] at h1

/-- **The stages never contradict each other** if Hall's inequality holds. -/
theorem forced_isRowMatching (hH : HallTargets S T row s) (k : ℕ) :
    IsRowMatching (used (forced S T row s k)) (done row s (forced S T row s k)) row s (forced S T row s k) := by
  induction k with
  | zero =>
    refine ⟨fun i x hx => absurd hx (Set.notMem_empty x), ?_, fun i x hx => absurd hx (Set.notMem_empty x), ?_⟩
    · rintro x ⟨i, hi⟩
      exact absurd hi (Set.notMem_empty x)
    · rintro j y ⟨i, -, hi⟩
      exact absurd hi (Set.notMem_empty _)
  | succ k ih =>
    set P := forced S T row s k with hP
    have hPS : ∀ i, P i ⊆ S := fun i x hx => (forced_subset k i hx).1
    -- a source is not taken twice
    have hsrc : ∀ x i i', x ∈ force S T row s P i → x ∈ force S T row s P i' → i = i' := by
      rintro x i i' (hi | hi) (hi' | hi')
      · exact (ih.source x ⟨i, hi⟩).unique hi hi'
      · exact absurd ⟨i, hi⟩ hi'.2.2.1
      · exact absurd ⟨i', hi'⟩ hi.2.2.1
      · by_contra hii
        by_cases hq : (row i, s i • x) = (row i', s i' • x)
        · obtain ⟨e1, e2⟩ := Prod.mk.inj hq
          have h1 : (s i')⁻¹ • s i • x = x := by rw [e2, inv_smul_smul]
          have h2 := hi.2.2.2.2 i' e1.symm (Ne.symm hii)
          rw [h1] at h2
          exact hi.2.2.1 (h2 hi.1)
        · -- two new targets share their only unused source
          set q : J × Z := (row i, s i • x) with hqdef
          set q' : J × Z := (row i', s i' • x) with hqdef'
          have hother : ∀ z ∈ (srcs S row s q ∪ srcs S row s q').erase x, z ∈ used P := by
            intro z hz
            obtain ⟨hzx, hz⟩ := Finset.mem_erase.1 hz
            rcases Finset.mem_union.1 hz with hz | hz
            · obtain ⟨l, hl, hlS, rfl⟩ := mem_srcs.1 hz
              exact hi.2.2.2.2 l hl (fun e => hzx (by rw [e]; exact inv_smul_smul _ _)) hlS
            · obtain ⟨l, hl, hlS, rfl⟩ := mem_srcs.1 hz
              exact hi'.2.2.2.2 l hl (fun e => hzx (by rw [e]; exact inv_smul_smul _ _)) hlS
          obtain ⟨D, hD, hXD⟩ := exists_closed k _ hother
          have hqD : q ∉ D := fun h => hi.2.2.2.1 (hD.1 q h)
          have hqD' : q' ∉ D := fun h => hi'.2.2.2.1 (hD.1 q' h)
          have hT : ∀ p ∈ insert q (insert q' D), p.2 ∈ T p.1 := by
            intro p hp
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact hi.2.1
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact hi'.2.1
            · exact done_subset k _ (hD.1 p hp)
          have h1 := hH _ hT
          have h2 : nbhd S row s (insert q (insert q' D)) ⊆ insert x (nbhd S row s D) := by
            intro z hz
            obtain ⟨p, hp, hzp⟩ := mem_nbhd.1 hz
            by_cases hzx : z = x
            · exact hzx ▸ Finset.mem_insert_self _ _
            refine Finset.mem_insert_of_mem ?_
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact hXD (Finset.mem_erase.2 ⟨hzx, Finset.mem_union_left _ hzp⟩)
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact hXD (Finset.mem_erase.2 ⟨hzx, Finset.mem_union_right _ hzp⟩)
            · exact mem_nbhd.2 ⟨p, hp, hzp⟩
          have h3 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
          rw [Finset.card_insert_of_notMem (by
            rw [Finset.mem_insert, not_or]
            exact ⟨hq, hqD⟩), Finset.card_insert_of_notMem hqD'] at h1
          have h4 := hD.card ih hPS
          omega
    -- a target is not finished twice
    have htgt : ∀ j y i i', row i = j → row i' = j → (s i)⁻¹ • y ∈ force S T row s P i → (s i')⁻¹ • y ∈ force S T row s P i' →
        i = i' := by
      rintro j y i i' hij hij' (hi | hi) (hi' | hi')
      · exact (ih.target j y ⟨i, hij, hi⟩).unique ⟨hij, hi⟩ ⟨hij', hi'⟩
      · refine absurd ?_ hi'.2.2.2.1
        rw [smul_inv_smul, hij']
        exact ⟨i, hij, hi⟩
      · refine absurd ?_ hi.2.2.2.1
        rw [smul_inv_smul, hij]
        exact ⟨i', hij', hi'⟩
      · by_contra hii
        have h1 := hi.2.2.2.2 i' (hij'.trans hij.symm) (Ne.symm hii)
        rw [smul_inv_smul] at h1
        exact hi'.2.2.1 (h1 hi'.1)
    refine ⟨fun i x hx => ⟨i, hx⟩, fun x ⟨i, hi⟩ => ⟨i, hi, fun i' hi' => hsrc x i' i hi' hi⟩,
      fun i x hx => ⟨i, rfl, by rw [inv_smul_smul]; exact hx⟩, fun j y ⟨i, hij, hi⟩ => ⟨i, ⟨hij, hi⟩, fun i' hi' => ?_⟩⟩
    exact htgt j y i' i hi'.1 hij hi'.2 hi

end Hall

section Rest

variable [Fintype ι]

/-- **Tight sets without cycles are finished** after at most as many stages as they have targets. -/
theorem done_of_tight (hH : HallTargets S T row s) {E : Finset (J × Z)} (hE : ∀ q ∈ E, q.2 ∈ T q.1)
    (htight : (nbhd S row s E).card = E.card) (hforest : IsForest S row s E) :
    ∀ q ∈ E, q.2 ∈ done row s (forced S T row s E.card) q.1 := by
  have key : ∀ k, (∀ q ∈ E, q.2 ∈ done row s (forced S T row s k) q.1) ∨
      k ≤ (E.filter fun q => q.2 ∈ done row s (forced S T row s k) q.1).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      by_cases hall : ∀ q ∈ E, q.2 ∈ done row s (forced S T row s k) q.1
      · exact Or.inl fun q hq => done_force_mono _ (hall q hq)
      right
      replace ih := ih.resolve_left hall
      set P := forced S T row s k with hP
      have hM := forced_isRowMatching hH k
      rw [← hP] at hM
      set D := E.filter fun q => q.2 ∈ done row s P q.1 with hD
      set E₀ := E.filter fun q => q.2 ∉ done row s P q.1 with hE₀
      set X₀ := (nbhd S row s E).filter fun x => x ∉ used P with hX₀
      set X₁ := (nbhd S row s E).filter fun x => x ∈ used P with hX₁
      have hcardE : D.card + E₀.card = E.card := Finset.card_filter_add_card_filter_not _
      have hcardX : X₁.card + X₀.card = (nbhd S row s E).card := Finset.card_filter_add_card_filter_not _
      have hDX : D.card ≤ X₁.card := by
        have h1 : ∀ q : D, ∃ i, row i = q.1.1 ∧ (s i)⁻¹ • q.1.2 ∈ P i := fun q => (Finset.mem_filter.1 q.2).2
        choose f hf hf' using h1
        rw [← Finset.card_attach]
        refine Finset.card_le_card_of_injOn (fun q => (s (f q))⁻¹ • q.1.2) (fun q _ => ?_) fun q _ q' _ e => ?_
        · refine Finset.mem_filter.2 ⟨mem_nbhd.2 ⟨q.1, (Finset.mem_filter.1 q.2).1, mem_srcs.2 ⟨f q, hf q, ?_, rfl⟩⟩, f q, hf' q⟩
          exact (forced_subset k _ (hf' q)).1
        · have h2 : (s (f q))⁻¹ • q.1.2 = (s (f q'))⁻¹ • q'.1.2 := e
          have h3 : f q = f q' := (hM.source _ ⟨f q, hf' q⟩).unique (hf' q) (by rw [h2]; exact hf' q')
          rw [h3] at h2
          exact Subtype.ext (Prod.ext (by rw [← hf q, ← hf q', h3]) (smul_left_cancel _ h2))
      have hE₀ne : E₀.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        refine hall fun q hq => ?_
        by_contra h1
        have h2 : q ∈ E₀ := Finset.mem_filter.2 ⟨hq, h1⟩
        rw [h] at h2
        exact Finset.notMem_empty q h2
      obtain ⟨q, hq, hdeg⟩ : ∃ q ∈ E₀, degIn row s X₀ q ≤ 1 := by
        by_contra hno
        push Not at hno
        have h1 := hforest E₀ (Finset.filter_subset _ _) hE₀ne X₀ (Finset.filter_subset _ _)
        have h2 : ∑ _q ∈ E₀, 2 ≤ ∑ q ∈ E₀, degIn row s X₀ q := Finset.sum_le_sum fun q hq => hno q hq
        rw [Finset.sum_const, smul_eq_mul] at h2
        omega
      obtain ⟨hqE, hqD⟩ := Finset.mem_filter.1 hq
      -- the target is finished at the next stage
      have hnew : q.2 ∈ done row s (forced S T row s (k + 1)) q.1 := by
        have hmemX : ∀ i, row i = q.1 → (s i)⁻¹ • q.2 ∈ S → (s i)⁻¹ • q.2 ∉ used P → (s i)⁻¹ • q.2 ∈ X₀ :=
          fun i hi hS hu => Finset.mem_filter.2 ⟨mem_nbhd.2 ⟨q, hqE, mem_srcs.2 ⟨i, hi, hS, rfl⟩⟩, hu⟩
        by_cases hzero : ∃ i, row i = q.1 ∧ (s i)⁻¹ • q.2 ∈ X₀
        · obtain ⟨i, hi, hiX⟩ := hzero
          have huniq : ∀ i', row i' = q.1 → (s i')⁻¹ • q.2 ∈ X₀ → i' = i := fun i' hi' hiX' =>
            Finset.card_le_one.1 hdeg i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi', hiX'⟩) i
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hiX⟩)
          obtain ⟨hiN, hiu⟩ := Finset.mem_filter.1 hiX
          have hiS : (s i)⁻¹ • q.2 ∈ S := by
            obtain ⟨p, -, hp⟩ := mem_nbhd.1 hiN
            obtain ⟨l, -, hl, -⟩ := mem_srcs.1 hp
            exact hl
          refine ⟨i, hi, Or.inr ⟨hiS, ?_, hiu, ?_, fun i' hi' hne hS' => ?_⟩⟩
          · rw [smul_inv_smul, hi]
            exact hE q hqE
          · rw [smul_inv_smul, hi]
            exact hqD
          · rw [smul_inv_smul] at hS' ⊢
            by_contra hu
            exact hne (huniq i' (hi'.trans hi) (hmemX i' (hi'.trans hi) hS' hu))
        · -- all sources of the target would be used, against Hall's inequality
          exfalso
          push Not at hzero
          obtain ⟨C, hC, hsC⟩ := exists_closed (T := T) k (srcs S row s q) fun x hx => by
            obtain ⟨i, hi, hiS, rfl⟩ := mem_srcs.1 hx
            by_contra hu
            exact hzero i hi (hmemX i hi hiS hu)
          have hqC : q ∉ C := fun h => hqD (hC.1 q h)
          have h1 := hH (insert q C) fun p hp => by
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact hE _ hqE
            · exact done_subset k _ (hC.1 p hp)
          have h2 : nbhd S row s (insert q C) ⊆ nbhd S row s C := fun z hz => by
            obtain ⟨p, hp, hzp⟩ := mem_nbhd.1 hz
            rcases Finset.mem_insert.1 hp with rfl | hp
            · exact hsC hzp
            · exact mem_nbhd.2 ⟨p, hp, hzp⟩
          have h3 := Finset.card_le_card h2
          rw [Finset.card_insert_of_notMem hqC] at h1
          have h4 := hC.card hM fun i x hx => (forced_subset k i hx).1
          omega
      have hsub : insert q D ⊆ E.filter fun q => q.2 ∈ done row s (forced S T row s (k + 1)) q.1 := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact Finset.mem_filter.2 ⟨hqE, hnew⟩
        · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
          exact Finset.mem_filter.2 ⟨hp1, done_force_mono _ hp2⟩
      have hqD' : q ∉ D := fun h => hqD (Finset.mem_filter.1 h).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hqD'] at h1
      omega
  rcases key E.card with h | h
  · exact h
  · have h1 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h
    intro q hq
    rw [← h1] at hq
    exact (Finset.mem_filter.1 hq).2

theorem done_mono {k l : ℕ} (hkl : k ≤ l) (j : J) :
    done row s (forced S T row s k) j ⊆ done row s (forced S T row s l) j := by
  induction l, hkl using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih => exact ih.trans (done_force_mono j)

/-- **The hypotheses of Lemma 9.** Sets of sources have at least twice as many neighbors. A set of targets that does not split
into two parts without common sources has more sources than targets, by a fixed factor. The only exceptions are sets of bounded
size with as many sources as targets, and their graphs have no cycles. -/
structure Peelable (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (N : ℕ) : Prop where
  pos : 0 < N
  source : ∀ (E : Finset Z) (Y : Finset (J × Z)), (∀ x ∈ E, x ∈ S) →
    (∀ x ∈ E, ∀ i, s i • x ∈ T (row i) → (row i, s i • x) ∈ Y) → 2 * E.card ≤ Y.card
  target : ∀ E : Finset (J × Z), (∀ q ∈ E, q.2 ∈ T q.1) → E.Nonempty → Indecomposable S row s E →
    (N + 1) * E.card ≤ N * (nbhd S row s E).card ∨
      ((nbhd S row s E).card = E.card ∧ E.card ≤ N ∧ IsForest S row s E)

/-- Induction over decompositions into parts without common sources. -/
theorem indecomposable_induction {p : Finset (J × Z) → Prop} (h0 : p ∅)
    (h1 : ∀ E, E.Nonempty → Indecomposable S row s E → p E)
    (h2 : ∀ E₁ E₂, Disjoint E₁ E₂ → Disjoint (nbhd S row s E₁) (nbhd S row s E₂) → p E₁ → p E₂ → p (E₁ ∪ E₂)) (E) : p E := by
  induction E using Finset.strongInduction with
  | H E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact h0
    by_cases hind : Indecomposable S row s E
    · exact h1 E hne hind
    · rw [Indecomposable] at hind
      push Not at hind
      obtain ⟨E₁, E₂, rfl, hE₁, hE₂, hd, hn⟩ := hind
      refine h2 E₁ E₂ hd hn (ih E₁ ?_) (ih E₂ ?_)
      · refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun e => ?_⟩
        obtain ⟨q, hq⟩ := hE₂
        have h3 : q ∈ E₁ := by rw [e]; exact Finset.mem_union_right _ hq
        exact Finset.disjoint_left.1 hd h3 hq
      · refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun e => ?_⟩
        obtain ⟨q, hq⟩ := hE₁
        have h3 : q ∈ E₂ := by rw [e]; exact Finset.mem_union_left _ hq
        exact Finset.disjoint_left.1 hd hq h3

variable {N : ℕ}

theorem Peelable.hall (h : Peelable S T row s N) : HallTargets S T row s := by
  intro E
  induction E using indecomposable_induction (S := S) (row := row) (s := s) with
  | h0 => exact fun _ => Nat.zero_le _
  | h1 E hne hind =>
    intro hE
    rcases h.target E hE hne hind with h1 | h1
    · have h2 : N * E.card ≤ N * (nbhd S row s E).card := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ N)) h1
      exact Nat.le_of_mul_le_mul_left h2 h.pos
    · exact h1.1.ge
  | h2 E₁ E₂ hd hn ih₁ ih₂ =>
    intro hE
    rw [Finset.card_union_of_disjoint hd, nbhd_union, Finset.card_union_of_disjoint hn]
    exact Nat.add_le_add (ih₁ fun q hq => hE q (Finset.mem_union_left _ hq)) (ih₂ fun q hq => hE q (Finset.mem_union_right _ hq))

/-- **The surplus** of a finite set of targets is at least a fixed share of its unfinished targets. -/
theorem Peelable.surplus (h : Peelable S T row s N) (E : Finset (J × Z)) : (∀ q ∈ E, q.2 ∈ T q.1) →
    N * E.card + (E.filter fun q => q.2 ∉ done row s (forced S T row s N) q.1).card ≤ N * (nbhd S row s E).card := by
  induction E using indecomposable_induction (S := S) (row := row) (s := s) with
  | h0 => simp
  | h1 E hne hind =>
    intro hE
    rcases h.target E hE hne hind with h1 | ⟨h1, h2, h3⟩
    · have h4 := Finset.card_filter_le E fun q => q.2 ∉ done row s (forced S T row s N) q.1
      have h5 : (N + 1) * E.card = N * E.card + E.card := by ring
      omega
    · have h4 : (E.filter fun q => q.2 ∉ done row s (forced S T row s N) q.1) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun q hq => not_not.2 (done_mono h2 _ (done_of_tight h.hall hE h1 h3 q hq))
      rw [h4, Finset.card_empty, h1, add_zero]
  | h2 E₁ E₂ hd hn ih₁ ih₂ =>
    intro hE
    have h1 := ih₁ fun q hq => hE q (Finset.mem_union_left _ hq)
    have h2 := ih₂ fun q hq => hE q (Finset.mem_union_right _ hq)
    rw [Finset.filter_union, Finset.card_union_of_disjoint hd, nbhd_union, Finset.card_union_of_disjoint hn, mul_add, mul_add]
    have h3 := Finset.card_union_le (E₁.filter fun q => q.2 ∉ done row s (forced S T row s N) q.1)
      (E₂.filter fun q => q.2 ∉ done row s (forced S T row s N) q.1)
    omega

/-- **The remaining graph has a margin.** -/
theorem Peelable.expands (h : Peelable S T row s N) :
    Expands (S \ used (forced S T row s N)) (fun j => T j \ done row s (forced S T row s N) j) row s (1 + 1 / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h.pos
  have hM := forced_isRowMatching h.hall N
  constructor
  · intro E Y hE hY
    have h1 := h.source E Y (fun x hx => (hE x hx).1) fun x hx i hi => by
      refine hY x hx i ⟨hi, fun hd => (hE x hx).2 ?_⟩
      -- a finished target has no unused source
      obtain ⟨i₀, hi₀, hx₀⟩ := hd
      have h2 := used_of_done N hx₀ hi₀.symm
      rw [smul_inv_smul, inv_smul_smul] at h2
      exact h2 (hE x hx).1
    have h2 : (2 : ℝ) * E.card ≤ Y.card := by exact_mod_cast h1
    have h3 : 1 / (N : ℝ) ≤ 1 := by rwa [div_le_one hN]
    have h4 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    nlinarith
  · intro F X hF hX
    obtain ⟨D, hD, hFD⟩ := exists_closed (S := S) (T := T) (row := row) (s := s) N
      ((nbhd S row s F).filter fun x => x ∈ used (forced S T row s N)) fun x hx => (Finset.mem_filter.1 hx).2
    have hdisj : Disjoint F D := Finset.disjoint_left.2 fun q hq hq' => (hF q hq).2 (hD.1 q hq')
    have h1 := h.surplus (F ∪ D) fun q hq => by
      rcases Finset.mem_union.1 hq with hq | hq
      · exact (hF q hq).1
      · exact done_subset N _ (hD.1 q hq)
    have h2 : F ⊆ (F ∪ D).filter fun q => q.2 ∉ done row s (forced S T row s N) q.1 := fun q hq =>
      Finset.mem_filter.2 ⟨Finset.mem_union_left _ hq, (hF q hq).2⟩
    have h3 : nbhd S row s (F ∪ D) ⊆ X ∪ nbhd S row s D := by
      rw [nbhd_union]
      refine Finset.union_subset (fun x hx => ?_) Finset.subset_union_right
      by_cases hu : x ∈ used (forced S T row s N)
      · exact Finset.mem_union_right _ (hFD (Finset.mem_filter.2 ⟨hx, hu⟩))
      · obtain ⟨q, hq, hxq⟩ := mem_nbhd.1 hx
        obtain ⟨i, hi, hiS, rfl⟩ := mem_srcs.1 hxq
        exact Finset.mem_union_left _ (hX q hq i hi ⟨hiS, hu⟩)
    have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    have h5 := hD.card hM fun i x hx => (forced_subset N i hx).1
    have h6 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have h7 : (N + 1) * F.card ≤ N * X.card := by
      have h8 : N * (nbhd S row s (F ∪ D)).card ≤ N * (X.card + D.card) := Nat.mul_le_mul_left _ (by omega)
      have h9 : N * (F.card + D.card) = N * F.card + N * D.card := by ring
      have h10 : N * (X.card + D.card) = N * X.card + N * D.card := by ring
      have h11 : (N + 1) * F.card = N * F.card + F.card := by ring
      omega
    have h8 : ((N : ℝ) + 1) * F.card ≤ N * X.card := by exact_mod_cast h7
    have h9 : (1 + 1 / (N : ℝ)) * F.card = ((N : ℝ) + 1) * F.card / N := by field_simp
    rw [h9, div_le_iff₀ hN]
    linarith

/-- The forced pairs and a matching of the rest. -/
theorem Peelable.union (h : Peelable S T row s N) {P : ι → Set Z}
    (hP : IsRowMatching (S \ used (forced S T row s N)) (fun j => T j \ done row s (forced S T row s N) j) row s P) :
    IsRowMatching S T row s fun i => forced S T row s N i ∪ P i := by
  have h1 := (forced_isRowMatching h.hall N).union hP (fun x hx hx' => hx'.2 hx) fun j y hy hy' => hy'.2 hy
  have h2 : used (forced S T row s N) ∪ S \ used (forced S T row s N) = S :=
    Set.union_diff_cancel fun x ⟨i, hi⟩ => (forced_subset N i hi).1
  have h3 : (fun j => done row s (forced S T row s N) j ∪ T j \ done row s (forced S T row s N) j) = T :=
    funext fun j => Set.union_diff_cancel fun y hy => done_subset N j hy
  rwa [h2, h3] at h1

/-- **Lemma 9 without a topology.** -/
theorem Peelable.exists_matching (h : Peelable S T row s N) : ∃ P : ι → Set Z, IsRowMatching S T row s P := by
  have h1 := h.expands
  have h2 : Expands (S \ used (forced S T row s N)) (fun j => T j \ done row s (forced S T row s N) j) row s 1 := by
    have h3 : (1 : ℝ) ≤ 1 + 1 / N := by
      have : (0 : ℝ) ≤ 1 / N := by positivity
      linarith
    exact ⟨fun E Y hE hY => (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans (h1.source E Y hE hY),
      fun F X hF hX => (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans (h1.target F X hF hX)⟩
  obtain ⟨P, hP⟩ := ordinaryHall h2
  exact ⟨_, h.union hP⟩

section Clopen

variable [TopologicalSpace Z] [ContinuousConstSMul Γ Z]

theorem isClopen_used {P : ι → Set Z} (hP : ∀ i, IsClopen (P i)) : IsClopen (used P) := by
  have h1 : used P = ⋃ i, P i := by
    ext x
    simp [used]
  rw [h1]
  exact isClopen_iUnion_of_finite hP

theorem isClopen_done {P : ι → Set Z} (hP : ∀ i, IsClopen (P i)) (j : J) : IsClopen (done row s P j) := by
  have h1 : done row s P j = ⋃ i, {y | row i = j ∧ (s i)⁻¹ • y ∈ P i} := by
    ext y
    simp [done]
  rw [h1]
  refine isClopen_iUnion_of_finite fun i => ?_
  by_cases hi : row i = j
  · have h2 : {y | row i = j ∧ (s i)⁻¹ • y ∈ P i} = (fun y => (s i)⁻¹ • y) ⁻¹' P i := by
      ext y
      simp [hi]
    rw [h2]
    exact (hP i).preimage (continuous_const_smul _)
  · have h2 : {y | row i = j ∧ (s i)⁻¹ • y ∈ P i} = ∅ := by
      ext y
      simp [hi]
    rw [h2]
    exact isClopen_empty

/-- **Each stage is clopen.** -/
theorem isClopen_force (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) {P : ι → Set Z} (hP : ∀ i, IsClopen (P i)) (i : ι) :
    IsClopen (force S T row s P i) := by
  have hu := isClopen_used hP
  have hd := isClopen_done (row := row) (s := s) hP (row i)
  have h1 : force S T row s P i = P i ∪ (S ∩ (fun x => s i • x) ⁻¹' T (row i) ∩ (used P)ᶜ ∩
      ((fun x => s i • x) ⁻¹' done row s P (row i))ᶜ ∩
        ⋂ i', {x | row i' = row i → i' ≠ i → (s i')⁻¹ • s i • x ∈ S → (s i')⁻¹ • s i • x ∈ used P}) := by
    ext x
    simp only [force, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iInter,
      and_assoc]
  rw [h1]
  refine (hP i).union (((((hS.inter ((hT _).preimage (continuous_const_smul _))).inter hu.compl).inter
    (hd.preimage (continuous_const_smul _)).compl)).inter (isClopen_iInter_of_finite fun i' => ?_))
  have hc : Continuous fun x : Z => (s i')⁻¹ • s i • x := (continuous_const_smul _).comp (continuous_const_smul _)
  by_cases hi : row i' = row i ∧ i' ≠ i
  · have h2 : {x | row i' = row i → i' ≠ i → (s i')⁻¹ • s i • x ∈ S → (s i')⁻¹ • s i • x ∈ used P} =
        (fun x : Z => (s i')⁻¹ • s i • x) ⁻¹' (Sᶜ ∪ used P) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro h
        by_cases h3 : (s i')⁻¹ • s i • x ∈ S
        · exact Or.inr (h hi.1 hi.2 h3)
        · exact Or.inl h3
      · rintro (h | h) _ _ h3
        · exact absurd h3 h
        · exact h
    rw [h2]
    exact (hS.compl.union hu).preimage hc
  · have h2 : {x | row i' = row i → i' ≠ i → (s i')⁻¹ • s i • x ∈ S → (s i')⁻¹ • s i • x ∈ used P} = Set.univ :=
      Set.eq_univ_of_forall fun x h3 h4 => absurd ⟨h3, h4⟩ hi
    rw [h2]
    exact isClopen_univ

theorem isClopen_forced (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) (k : ℕ) (i : ι) : IsClopen (forced S T row s k i) := by
  induction k generalizing i with
  | zero => exact isClopen_empty
  | succ k ih => exact isClopen_force hS hT ih i

/-- **Lemma 9 with clopen pieces.** -/
theorem Peelable.exists_clopen_matching [T2Space Z] [RegularSpace Z] [Countable Z] [Countable J] (h : Peelable S T row s N)
    (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) :
    ∃ P : ι → Set Z, IsRowMatching S T row s P ∧ ∀ i, IsClopen (P i) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h.pos
  have hf := isClopen_forced (row := row) (s := s) hS hT N
  obtain ⟨P, hP, hP'⟩ := clopenHall (hS.diff (isClopen_used hf)) (fun j => (hT j).diff (isClopen_done hf j))
    (show 0 < 1 / (N : ℝ) by positivity) h.expands
  exact ⟨_, h.union hP, fun i => (hf i).union (hP' i)⟩

end Clopen

end Rest

end Paper4
