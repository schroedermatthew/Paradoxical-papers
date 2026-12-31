import Paper4.Lemma2

/-!
# Paper 4: sources that are occupied (Section 9.9)

The points of `X` are needed as sources in row C. If two of the three sources of a target in row A are occupied by other targets, then
the third one is needed for this target. In this way more and more sources become occupied. We compare the volume of the
targets for which exactly one label is excluded with the volume of `X`. Lemma 2 then gives an inequality for row B.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sources that are occupied after `j` steps: for `none` by row C, and for `some i` by the target in row A that the motion
`a i` reaches from there. -/
def occupied (a : Fin 3 → E ≃ᵢ E) (X : Set E) : ℕ → Option (Fin 3) → Set E
  | _, none => X
  | 0, some _ => ∅
  | j + 1, some i => {z | ∀ k, k ≠ i → ∃ t, t ≠ some k ∧ (a k).symm (a i z) ∈ occupied a X j t}

/-- The targets of row A for which the label `k` is excluded after `j` steps, since its source is occupied by another target. -/
def excluded (a : Fin 3 → E ≃ᵢ E) (X : Set E) (j : ℕ) (k : Fin 3) : Set E := {y | ∃ t, t ≠ some k ∧ (a k).symm y ∈ occupied a X j t}

section Elementary

variable {a : Fin 3 → E ≃ᵢ E} {X S : Set E}

theorem occupied_none (j : ℕ) : occupied a X j none = X := by
  cases j <;> rfl

theorem occupied_mono (j : ℕ) : ∀ t, occupied a X j t ⊆ occupied a X (j + 1) t := by
  induction j with
  | zero =>
    rintro (_ | i)
    · exact subset_rfl
    · exact empty_subset _
  | succ j ih =>
    rintro (_ | i)
    · exact subset_rfl
    · intro z hz k hk
      obtain ⟨t, ht, h⟩ := hz k hk
      exact ⟨t, ht, ih t h⟩

theorem isOpen_excluded {j : ℕ} (h : ∀ t, IsOpen (occupied a X j t)) (k : Fin 3) : IsOpen (excluded a X j k) := by
  have h1 : excluded a X j k = ⋃ t : Option (Fin 3), ⋃ _ : t ≠ some k, (a k).symm ⁻¹' occupied a X j t := by
    ext y
    simp [excluded]
  rw [h1]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ => (h t).preimage (a k).symm.continuous

theorem occupied_succ (j : ℕ) (i : Fin 3) :
    occupied a X (j + 1) (some i) = ⋂ k : Fin 3, ⋂ _ : k ≠ i, a i ⁻¹' excluded a X j k := by
  ext z
  simp only [mem_iInter]
  exact Iff.rfl

theorem isOpen_occupied (hX : IsOpen X) (j : ℕ) : ∀ t, IsOpen (occupied a X j t) := by
  induction j with
  | zero =>
    rintro (_ | i)
    · exact hX
    · exact isOpen_empty
  | succ j ih =>
    rintro (_ | i)
    · exact hX
    · rw [occupied_succ]
      exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => (isOpen_excluded ih k).preimage (a i).continuous

theorem exists_ne_three (i : Fin 3) : ∃ k : Fin 3, k ≠ i := by
  revert i
  decide

theorem occupied_subset (ha : ∀ k x, a k x ∈ S ↔ x ∈ S) (hXS : X ⊆ S) (j : ℕ) : ∀ t, occupied a X j t ⊆ S := by
  induction j with
  | zero =>
    rintro (_ | i)
    · exact hXS
    · exact empty_subset _
  | succ j ih =>
    rintro (_ | i)
    · exact hXS
    · intro z hz
      obtain ⟨k, hk⟩ := exists_ne_three i
      obtain ⟨t, -, h⟩ := hz k hk
      have h1 := (ha k _).2 (ih t h)
      rw [(a k).apply_symm_apply] at h1
      exact (ha i z).1 h1

theorem pair_eq (j : ℕ) (k : Fin 3) :
    excluded a X j (k + 1) ∩ excluded a X j (k + 2) = (a k).symm ⁻¹' occupied a X (j + 1) (some k) := by
  have h1 : ∀ k k' : Fin 3, k' ≠ k ↔ k' = k + 1 ∨ k' = k + 2 := by decide
  ext y
  constructor
  · rintro ⟨hy, hy'⟩ k' hk'
    rw [(a k).apply_symm_apply]
    rcases (h1 k k').1 hk' with rfl | rfl
    · exact hy
    · exact hy'
  · intro hy
    have h2 : ∀ k', k' ≠ k → y ∈ excluded a X j k' := fun k' hk' => by
      have h3 := hy k' hk'
      rwa [(a k).apply_symm_apply] at h3
    exact ⟨h2 _ ((h1 k _).2 (Or.inl rfl)), h2 _ ((h1 k _).2 (Or.inr rfl))⟩

theorem excluded_eq (j : ℕ) (k : Fin 3) : excluded a X j k =
    (a k).symm ⁻¹' (X ∪ (occupied a X j (some (k + 1)) ∪ occupied a X j (some (k + 2)))) := by
  have h1 : ∀ (k : Fin 3) (t : Option (Fin 3)), t ≠ some k ↔ t = none ∨ t = some (k + 1) ∨ t = some (k + 2) := by decide
  ext y
  constructor
  · rintro ⟨t, ht, hy⟩
    rcases (h1 k t).1 ht with rfl | rfl | rfl
    · rw [occupied_none] at hy
      exact Or.inl hy
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
  · rintro (hy | hy | hy)
    · exact ⟨none, by simp, by rw [occupied_none]; exact hy⟩
    · exact ⟨_, (h1 k _).2 (Or.inr (Or.inl rfl)), hy⟩
    · exact ⟨_, (h1 k _).2 (Or.inr (Or.inr rfl)), hy⟩

end Elementary

section Closures

variable {a : Fin 3 → E ≃ᵢ E} {X S : Set E} {V : Option (Fin 3) → Set E}

theorem subset_closure_of_image {e : E ≃ᵢ E} {A C : Set E} (h : e.symm ⁻¹' A ⊆ closure (e '' C)) : A ⊆ closure C := by
  intro x hx
  have h2 : e x ∈ e.symm ⁻¹' A := by
    rw [mem_preimage, e.symm_apply_apply]
    exact hx
  have h3 : x ∈ e.toHomeomorph ⁻¹' closure (e '' C) := h h2
  rw [e.toHomeomorph.preimage_closure] at h3
  refine closure_mono ?_ h3
  rintro z ⟨w, hw, hzw⟩
  rw [← e.injective hzw]
  exact hw

/-- An excluded label is not used. -/
theorem excluded_disjoint (hV : ∀ t, IsOpen (V t)) (hVd : ∀ t t', t ≠ t' → Disjoint (V t) (V t')) {j : ℕ}
    (h : ∀ t, occupied a X j t ⊆ closure (V t)) (k : Fin 3) : Disjoint (excluded a X j k) (a k '' V (some k)) := by
  rw [disjoint_left]
  rintro y ⟨t, ht, hy⟩ ⟨x, hx, rfl⟩
  rw [(a k).symm_apply_apply] at hy
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (h t hy) _ (hV (some k)) hx
  exact (hVd _ _ ht).le_bot ⟨hz', hz⟩

/-- **Occupied sources are used** by the row that occupies them. -/
theorem occupied_subset_closure (ha : ∀ k x, a k x ∈ S ↔ x ∈ S) (hX : IsOpen X) (hXS : X ⊆ S) (hV : ∀ t, IsOpen (V t))
    (hVd : ∀ t t', t ≠ t' → Disjoint (V t) (V t')) (hXV : X ⊆ closure (V none))
    (hrow : ∀ (K : Set (Fin 3)) (N : Set E), IsOpen N → N ⊆ S → (∀ i ∉ K, Disjoint N (a i '' V (some i))) →
      N ⊆ closure (⋃ i ∈ K, a i '' V (some i))) (j : ℕ) : ∀ t, occupied a X j t ⊆ closure (V t) := by
  induction j with
  | zero =>
    rintro (_ | i)
    · exact hXV
    · exact empty_subset _
  | succ j ih =>
    rintro (_ | i)
    · exact hXV
    · refine subset_closure_of_image (e := a i) ?_
      have h1 := hrow {i} ((a i).symm ⁻¹' occupied a X (j + 1) (some i)) ((isOpen_occupied hX _ _).preimage (a i).symm.continuous)
        (fun y hy => by
          have h2 := (ha i _).2 (occupied_subset ha hXS (j + 1) (some i) (show (a i).symm y ∈ occupied a X (j + 1) (some i) from hy))
          rwa [(a i).apply_symm_apply] at h2) (fun k hk => by
          refine (excluded_disjoint hV hVd ih k).mono_left fun y hy => ?_
          have h2 := hy k hk
          rwa [(a i).apply_symm_apply] at h2)
      simpa using h1

theorem occupied_disjoint (hX : IsOpen X) (hV : ∀ t, IsOpen (V t)) (hVd : ∀ t t', t ≠ t' → Disjoint (V t) (V t')) {j : ℕ}
    (h : ∀ t, occupied a X j t ⊆ closure (V t)) {t t' : Option (Fin 3)} (ht : t ≠ t') :
    Disjoint (occupied a X j t) (occupied a X j t') := by
  rw [disjoint_iff_inter_eq_empty]
  exact eq_empty_of_subset_closures ((isOpen_occupied hX j t).inter (isOpen_occupied hX j t')) (hV t) (hVd t t' ht)
    (inter_subset_left.trans (h t)) (inter_subset_right.trans (h t'))

end Closures

end Paper4
