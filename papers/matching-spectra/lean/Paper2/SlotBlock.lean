import Paper2.FiniteSplit

/-!
# A single block of slots (§§10.4 and 10.6)

The source is repeated once per row, and the two kinds of targets are
repeated once per corresponding column. The targets are allowed to overlap.
Refinement gives equal values to the two pieces in each matrix entry.
-/

open Classical
namespace Paper2

/-- §10.1. Split a finite tagged union by refining the values of its
individual clopens against the requested list. Distinct tags can carry
overlapping clopens. Each column is one part of the tagged partition. -/
theorem Pairing.Splitting.split_tagged {V Q : Type} [TopologicalSpace V] [AddCommMonoid Q]
    {μ : Set V → Q} (h : Pairing.Splitting μ) (hr : Refines Q)
    {I J : Type} [Fintype I] [Fintype J] (U : I → Set V) (hu : ∀ i, IsClopen (U i))
    (a : J → Q) (he : ∑ i, μ (U i) = ∑ j, a j) :
    ∃ P : I → J → Set V, (∀ i j, IsClopen (P i j)) ∧
      (∀ i, Pairwise fun j k => Disjoint (P i j) (P i k)) ∧ (∀ i, (⋃ j, P i j) = U i) ∧
      ∀ j, ∑ i, μ (P i j) = a j := by
  obtain ⟨M, row, col⟩ := hr (fun i => μ (U i)) a he
  choose P hp dp up vp using fun i => h.split_family (hu i) (M i) (row i)
  exact ⟨P, hp, dp, up, fun j =>
    (Finset.sum_congr rfl (fun i _ => vp i j)).trans (col j)⟩

private theorem slot_hits {V I : Type*} [Fintype I] (P : I → Set V)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) {U : Set V} (hu : (⋃ i, P i) = U)
    (x : V) :
    (∑ i, if x ∈ P i then 1 else 0 : ℕ) = if x ∈ U then 1 else 0 := by
  by_cases hx : x ∈ U
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu.symm ▸ hx : x ∈ ⋃ i, P i)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left hi, ite_eq_left hx]
    exact fun j _ h => ite_eq_right (Set.disjoint_left.mp (hd h.symm) hi)
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right fun hi => hx (hu ▸ Set.mem_iUnion.mpr ⟨i, hi⟩)

/-- A row has one part at each source point. A column has one part at
each point of its target, counting the extra column independently. -/
theorem slot_block {V Q : Type} [TopologicalSpace V] [AddCommMonoid Q]
    {μ : Set V → Q} {t : ℕ} (h : Pairing.Splitting μ) (hr : Refines Q)
    {A B Z : Set V} (ha : IsClopen A) (hb : IsClopen B) (hz : IsClopen Z)
    (he : t • μ A = t • μ B + μ Z) :
    ∃ P D : Fin t × Option (Fin t) → Set V,
      (∀ i, IsClopen (P i)) ∧ (∀ i, IsClopen (D i)) ∧
      (∀ i, P i ⊆ A) ∧ (∀ i, D i ⊆ B ∪ Z) ∧ (∀ i, μ (P i) = μ (D i)) ∧
      (∀ x, (∑ i, if x ∈ P i then 1 else 0 : ℕ) = if x ∈ A then t else 0) ∧
      (∀ x, (∑ i, if x ∈ D i then 1 else 0 : ℕ) =
        (if x ∈ B then t else 0) + (if x ∈ Z then 1 else 0)) := by
  let C (j : Option (Fin t)) := j.elim Z fun _ => B
  have hc (j) : IsClopen (C j) := by cases j <;> first | exact hz | exact hb
  have sub (j) : C j ⊆ B ∪ Z := by
    cases j
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  obtain ⟨P, hp, dp, up, col⟩ := h.split_tagged hr (fun _ : Fin t => A) (fun _ => ha)
    (fun j => μ (C j)) (by
    rw [Fintype.sum_option]
    change (∑ _ : Fin t, μ A) = μ Z + ∑ _ : Fin t, μ B
    simpa [add_comm (μ Z)] using he)
  choose D hd dd ud vd using fun j => h.split_family (hc j) (fun i => μ (P i j)) (col j)
  refine ⟨fun p => P p.1 p.2, fun p => D p.2 p.1, fun p => hp _ _, fun p => hd _ _,
    fun p => ?_, fun p => ?_, fun p => (vd p.2 p.1).symm, ?_, ?_⟩
  · rw [← up p.1]
    exact Set.subset_iUnion _ _
  · apply Set.Subset.trans _ (sub p.2)
    rw [← ud p.2]
    exact Set.subset_iUnion _ _
  · intro x
    rw [Fintype.sum_prod_type]
    simp_rw [fun i => slot_hits (P i) (dp i) (up i) x]
    by_cases hx : x ∈ A <;> simp [hx]
  · intro x
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [fun j => slot_hits (D j) (dd j) (ud j) x]
    rw [Fintype.sum_option, add_comm]
    change (∑ _ : Fin t, if x ∈ B then 1 else 0 : ℕ) + _ = _
    by_cases hx : x ∈ B <;> by_cases hy : x ∈ Z <;> simp [hx, hy, C]

end Paper2

