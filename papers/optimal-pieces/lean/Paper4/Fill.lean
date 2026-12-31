import Paper4.Matching

/-!
# Paper 4: filling the holes at the center (Sections 5.6 and 9.8)

A matching covers `B \ β₀` in every row and uses the sources outside of the sets `β j`. If one of the maps of row `j` takes `β j`
onto `β₀`, then these pieces complete the solution.
-/

namespace Paper4

open MulAction

variable {Γ Z ι ι' J : Type*} [Group Γ] [MulAction Γ Z] {B β₀ : Set Z} {β : J → Set Z} {row : ι → J} {s : ι → Γ} {P : ι → Set Z}

/-- The pieces of the matching, together with the sets `β j`. -/
def filled (P : ι → Set Z) (β : J → Set Z) (row' : ι' → J) (emb : ι → ι') (lam : J → ι') (i' : ι') : Set Z :=
  {x | (∃ i, emb i = i' ∧ x ∈ P i) ∨ lam (row' i') = i' ∧ x ∈ β (row' i')}

theorem IsRowMatching.fill (h : IsRowMatching (B \ ⋃ j, β j) (fun _ => B \ β₀) row s P) {row' : ι' → J} {s' : ι' → Γ}
    {emb : ι → ι'} {lam : J → ι'} (hrow : ∀ i, row' (emb i) = row i) (hs : ∀ i, s' (emb i) = s i)
    (hlam : ∀ j, row' (lam j) = j) (hβ : ∀ j, β j ⊆ B) (hβ₀ : β₀ ⊆ B) (hdisj : ∀ j j' x, x ∈ β j → x ∈ β j' → j = j')
    (hmap : ∀ j x, s' (lam j) • x ∈ β₀ ↔ x ∈ β j) :
    IsSolution B row' s' (filled P β row' emb lam) where
  subset i' x hx := by
    rcases hx with ⟨i, -, hx⟩ | ⟨-, hx⟩
    · exact (h.subset i hx).1
    · exact hβ _ hx
  disjoint x i₁ i₂ h₁ h₂ := by
    rcases h₁ with ⟨i, rfl, hx⟩ | ⟨hl, hx⟩ <;> rcases h₂ with ⟨i', rfl, hx'⟩ | ⟨hl', hx'⟩
    · exact congrArg emb ((h.source x (h.subset _ hx)).unique hx hx')
    · exact absurd (Set.mem_iUnion.2 ⟨_, hx'⟩) (h.subset _ hx).2
    · exact absurd (Set.mem_iUnion.2 ⟨_, hx⟩) (h.subset _ hx').2
    · rw [← hl, ← hl', hdisj _ _ x hx hx']
  maps i' x hx := by
    rcases hx with ⟨i, rfl, hx⟩ | ⟨hl, hx⟩
    · rw [hs]
      exact (h.maps i x hx).1
    · rw [← hl]
      exact hβ₀ ((hmap _ x).2 hx)
  target j y hy := by
    by_cases h0 : y ∈ β₀
    · refine ⟨lam j, ⟨hlam j, Or.inr ⟨by rw [hlam], ?_⟩⟩, ?_⟩
      · rw [hlam, ← hmap, smul_inv_smul]
        exact h0
      · rintro i' ⟨hj, hx⟩
        rcases hx with ⟨i, rfl, hx⟩ | ⟨hl, -⟩
        · have h1 := (h.maps i _ hx).2
          rw [hs, smul_inv_smul] at h1
          exact absurd h0 h1
        · rw [← hl, hj]
    · obtain ⟨i, ⟨hi, hx⟩, huniq⟩ := h.target j y ⟨hy, h0⟩
      refine ⟨emb i, ⟨(hrow i).trans hi, Or.inl ⟨i, rfl, by rw [hs]; exact hx⟩⟩, ?_⟩
      rintro i' ⟨hj, hx'⟩
      rcases hx' with ⟨i₁, rfl, hx'⟩ | ⟨hl, hx'⟩
      · rw [hs] at hx'
        rw [huniq i₁ ⟨(hrow i₁).symm.trans hj, hx'⟩]
      · rw [← hmap, hl, smul_inv_smul] at hx'
        exact absurd hx' h0
  cover x hx := by
    by_cases h0 : x ∈ ⋃ j, β j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h0
      exact ⟨lam j, Or.inr ⟨by rw [hlam], by rw [hlam]; exact hj⟩⟩
    · obtain ⟨i, hi, -⟩ := h.source x ⟨hx, h0⟩
      exact ⟨emb i, Or.inl ⟨i, rfl, hi⟩⟩

/-- The new pieces are clopen if all sets are clopen. -/
theorem isClopen_filled [TopologicalSpace Z] [Finite ι] (hP : ∀ i, IsClopen (P i)) (hβ : ∀ j, IsClopen (β j)) (row' : ι' → J)
    (emb : ι → ι') (lam : J → ι') (i' : ι') : IsClopen (filled P β row' emb lam i') := by
  have h1 : filled P β row' emb lam i' = (⋃ i : ι, {x | emb i = i' ∧ x ∈ P i}) ∪ {x | lam (row' i') = i' ∧ x ∈ β (row' i')} := by
    ext x
    simp [filled]
  rw [h1]
  refine (isClopen_iUnion_of_finite fun i => ?_).union ?_
  · by_cases h2 : emb i = i'
    · simpa [h2] using hP i
    · simp [h2, isClopen_empty]
  · by_cases h2 : lam (row' i') = i'
    · simpa [h2] using hβ (row' i')
    · simp [h2, isClopen_empty]

end Paper4
