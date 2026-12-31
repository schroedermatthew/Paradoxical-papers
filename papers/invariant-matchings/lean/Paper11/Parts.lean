import Paper11.Avoid

/-!
# Paper 11: disjoint parts (used in Section 10.3)

Finitely many nonempty clopen sets have pairwise disjoint nonempty clopen parts, when small clopen neighborhoods have arbitrarily small mass.
-/

namespace Paper11

open Set Function

variable {X : Type*} [TopologicalSpace X] {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ : Charge X (F × Γ)} {A : Set X}

theorem FillsOn.exists_disjoint_parts [Archimedean F] (h : FillsOn κ A) {ι : Type*} [Finite ι] {G : ι → Set X} (hG : ∀ i, G i ⊆ A) (hc : ∀ i, IsClopen (G i))
    (hne : ∀ i, (G i).Nonempty) : ∃ E : ι → Set X, (∀ i, E i ⊆ G i) ∧ (∀ i, IsClopen (E i)) ∧ (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, ∃ E : ι → Set X, (∀ i, E i ⊆ G i) ∧ (∀ i, IsClopen (E i)) ∧ (∀ i, (E i).Nonempty) ∧ (s : Set ι).PairwiseDisjoint E := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨G, fun _ => Subset.rfl, hc, hne, by simp⟩
    | insert a s ha ih =>
      obtain ⟨E, h1, h2, h3, h4⟩ := ih
      obtain ⟨ε, hε, hle⟩ := exists_pos_le (fun i => (κ (E i)).1) fun i => h.pos _ ((h1 i).trans (hG i)) (h2 i) (h3 i)
      obtain ⟨x, hx⟩ := hne a
      obtain ⟨W, hW, hWc, hxW, hWε⟩ := h.exists_small (hG a) (hc a) hx hε
      refine ⟨fun i => if i = a then W else E i \ W, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
      · change (if i = a then W else E i \ W) ⊆ G i
        by_cases hi : i = a
        · rw [ite_eq_left hi, hi]; exact hW
        · rw [ite_eq_right hi]; exact sdiff_subset.trans (h1 i)
      · change IsClopen (if i = a then W else E i \ W)
        by_cases hi : i = a
        · rw [ite_eq_left hi]; exact hWc
        · rw [ite_eq_right hi]; exact (h2 i).diff hWc
      · change (if i = a then W else E i \ W).Nonempty
        by_cases hi : i = a
        · rw [ite_eq_left hi]; exact ⟨x, hxW⟩
        · rw [ite_eq_right hi]
          refine ne_empty_iff_nonempty.1 fun h5 => ?_
          have h6 : E i ⊆ W := sdiff_eq_empty.1 h5
          exact absurd (h.mass_mono (hW.trans (hG a)) (h2 i) hWc h6) (not_le.2 (hWε.trans_le (hle i)))
      · intro i hi j hj hij
        change Disjoint (if i = a then W else E i \ W) (if j = a then W else E j \ W)
        by_cases h5 : i = a
        · rw [ite_eq_left h5, ite_eq_right fun h6 => hij (h5.trans h6.symm)]; exact disjoint_sdiff_right
        · by_cases h6 : j = a
          · rw [ite_eq_right h5, ite_eq_left h6]; exact disjoint_sdiff_left
          · rw [ite_eq_right h5, ite_eq_right h6]
            exact (h4 ((Finset.mem_insert.1 hi).resolve_left h5) ((Finset.mem_insert.1 hj).resolve_left h6) hij).mono sdiff_subset sdiff_subset
  obtain ⟨E, h2, h3, h4, h5⟩ := h1 Finset.univ
  exact ⟨E, h2, h3, h4, fun i j hij => h5 (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij⟩

end Paper11
