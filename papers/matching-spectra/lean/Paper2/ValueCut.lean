import Paper2.ValueStage

/-!
# Realizing a binary splitting request at a finite stage (§10.1)

Use two columns of a refinement matrix to determine how each cell should split.
A zero column entry gives the empty piece. The remaining entries are realized
geometrically by cutting nonempty clopens.
-/

namespace Paper2.ValueStage

open Classical

variable {X Q : Type} [TopologicalSpace X] [AddCommMonoid Q]

/-- Rows outside the requested union are given zero weight in the matrix.
Conicality makes both entries there zero. We restore each such row's original
weight on the second side of the cut. -/
private theorem distribute {I : Type} [Fintype I] (w : I → Q) (P : I → Prop)
    (hr : Refines Q) (hc : ∀ x y : Q, x + y = 0 → x = 0 ∧ y = 0)
    {a b : Q} (h : a + b = ∑ i, if P i then w i else 0) :
    ∃ f g : I → Q, (∀ i, f i + g i = w i) ∧
      (∑ i, if P i then f i else 0) = a ∧ (∑ i, if P i then g i else 0) = b := by
  obtain ⟨M, hrow, hcol⟩ := hr (fun i => if P i then w i else 0)
    (![a, b] : Fin 2 → Q) (by rw [Fin.sum_univ_two]; exact h.symm)
  simp only [Fin.sum_univ_two] at hrow
  have hz (i : I) (hi : ¬ P i) : M i 0 = 0 ∧ M i 1 = 0 :=
    hc _ _ ((hrow i).trans (ite_eq_right hi))
  refine ⟨fun i => M i 0, fun i => if P i then M i 1 else w i, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : P i
    · simpa only [ite_eq_left hi] using hrow i
    · simp [hi, (hz i hi).1]
  · refine Eq.trans ?_ (hcol 0)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : P i
    · exact ite_eq_left hi
    · simp [hi, (hz i hi).1]
  · refine Eq.trans ?_ (hcol 1)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : P i
    · simp [hi]
    · simp [hi, (hz i hi).2]

/-- A zero weight is realized by an empty clopen, including on an empty row. -/
private theorem realize_row
    (hc : ∀ x y : Q, x + y = 0 → x = 0 ∧ y = 0)
    (hs : ∀ C : Set X, IsClopen C → C.Nonempty →
      ∃ D : Set X, IsClopen D ∧ (C ∩ D).Nonempty ∧ (C \ D).Nonempty)
    (C : Set X) (hC : IsClopen C) (a b : Q)
    (h : C.Nonempty ↔ a + b ≠ 0) :
    ∃ D : Set X, IsClopen D ∧ ((C ∩ D).Nonempty ↔ a ≠ 0) ∧
      ((C \ D).Nonempty ↔ b ≠ 0) := by
  by_cases ha : a = 0
  · exact ⟨∅, isClopen_empty, by simp [ha], by simpa [ha] using h⟩
  by_cases hb : b = 0
  · exact ⟨Set.univ, isClopen_univ, by simpa [hb] using h, by simp [hb]⟩
  have hn : C.Nonempty := h.mpr fun he => ha (hc a b he).1
  obtain ⟨D, hD, h₁, h₂⟩ := hs C hC hn
  exact ⟨D, hD, iff_of_true h₁ ha, iff_of_true h₂ hb⟩

/-- Local choices of cuts in pairwise disjoint clopens can be combined into
a single clopen. Its restriction to each cell is the prescribed local cut. -/
private theorem realize_rows (s : Stage X Q)
    (hc : ∀ x y : Q, x + y = 0 → x = 0 ∧ y = 0)
    (hs : ∀ C : Set X, IsClopen C → C.Nonempty →
      ∃ D : Set X, IsClopen D ∧ (C ∩ D).Nonempty ∧ (C \ D).Nonempty)
    (f g : s.I → Q) (hfg : ∀ i, f i + g i = s.weight i) :
    ∃ D : Set X, IsClopen D ∧ (∀ i, (s.cell i ∩ D).Nonempty ↔ f i ≠ 0) ∧
      (∀ i, (s.cell i \ D).Nonempty ↔ g i ≠ 0) := by
  choose A hA hf hg using fun i =>
    realize_row hc hs (s.cell i) (s.clopen i) (f i) (g i) (by
      rw [hfg]; exact s.nonempty_iff i)
  let D := ⋃ i, s.cell i ∩ A i
  have hD : IsClopen D := isClopen_iUnion_of_finite fun i => (s.clopen i).inter (hA i)
  have mem (i : s.I) {x : X} (hx : x ∈ s.cell i) : x ∈ D ↔ x ∈ A i := by
    constructor
    · intro h
      obtain ⟨j, hj, hA⟩ := Set.mem_iUnion.mp h
      have e : i = j := by
        by_contra hij
        exact Set.disjoint_left.mp (s.disj hij) hx hj
      exact e.symm ▸ hA
    · exact fun h => Set.mem_iUnion.mpr ⟨i, hx, h⟩
  refine ⟨D, hD, fun i => ?_, fun i => ?_⟩
  · rw [← hf i]
    have e : s.cell i ∩ D = s.cell i ∩ A i := by
      ext x
      exact and_congr_right fun hx => mem i hx
    rw [e]
  · rw [← hg i]
    have e : s.cell i \ D = s.cell i \ A i := by
      ext x
      exact and_congr_right fun hx => not_congr (mem i hx)
    rw [e]

/-- Every requested pair of values for a union of cells can be realized in
an extension preserving the values of all previously resolved unions. -/
theorem Stage.split_exists (s : Stage X Q)
    (hr : Refines Q) (hc : ∀ x y : Q, x + y = 0 → x = 0 ∧ y = 0)
    (hs : ∀ C : Set X, IsClopen C → C.Nonempty →
      ∃ D : Set X, IsClopen D ∧ (C ∩ D).Nonempty ∧ (C \ D).Nonempty)
    {U : Set X} (hU : s.Covers U) {a b : Q} (h : a + b = s.val U) :
    ∃ t : Stage X Q, t.Extends s ∧ ∃ D : Set X, IsClopen D ∧
      t.Covers (U ∩ D) ∧ t.Covers (U \ D) ∧ t.val (U ∩ D) = a ∧ t.val (U \ D) = b := by
  obtain ⟨f, g, hfg, h₁, h₂⟩ := distribute s.weight (fun i => s.cell i ⊆ U) hr hc h
  obtain ⟨D, hD, hf, hg⟩ := realize_rows s hc hs f g hfg
  obtain ⟨t, ht, _, hcut⟩ := s.cut_exists hD f g hf hg hfg
  obtain ⟨hi, hd, ei, ed⟩ := hcut U hU
  exact ⟨t, ht, D, hD, hi, hd, ei.trans h₁, ed.trans h₂⟩

end Paper2.ValueStage

