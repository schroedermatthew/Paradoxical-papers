import Paper7.GreedyStages

/-! # Paper 7, §4.2. Coloring all stages in order -/

noncomputable section
open Set Function Classical Paper7.Pairing Paper7.Ordering
namespace Paper7.Greedy
variable {X I : Type} [MeasurableSpace X] [StandardBorelSpace X] [Fintype I]
    (v : I → X → X)

/-- A proper Borel coloring in one more color than the maximum degree. -/
theorem color {d : ℕ} (mv : ∀ i, Measurable (v i))
    (sym : ∀ x i, ∃ j, v j (v i x) = x) (ht : ∀ x, (near v x).card ≤ d) :
    ∃ a : X → Fin (d+1), Measurable a ∧ ∀ x i, v i x ≠ x → a x ≠ a (v i x) := by
  obtain ⟨t,mt,sep⟩ := stages v mv
  let L := {f : X → Fin (d+1) // Measurable f}
  let update (m : ℕ) (u : L) : L :=
    ⟨fun x => if t x = m then (refresh v mv ht u.val u.property).choose x else u.val x,
      (refresh v mv ht u.val u.property).choose_spec.1.ite
        (mt (measurableSet_singleton m)) u.property⟩
  let F : ℕ → L := Nat.rec (motive := fun _ => L) ⟨fun _ => 0,measurable_const⟩ update
  have eq (m : ℕ) : F (m+1) = update m (F m) := rfl
  let a (x) := (F (t x + 1)).val x
  have stable (x) (m : ℕ) (h : t x < m) : (F m).val x = a x := by
    induction h with
    | refl => rfl
    | step h ih =>
      rw [eq]
      simp only [update,ite_eq_right (Nat.ne_of_lt h)]
      exact ih
  have later (x i) (h : t (v i x) < t x) (ne : v i x ≠ x) : a x ≠ a (v i x) := by
    rw [← stable _ _ h]
    unfold a
    rw [eq]
    simp only [update,ite_true]
    exact (refresh v mv ht (F (t x)).val (F (t x)).property).choose_spec.2 x i ne
  refine ⟨a,measurable_switch (a := t) (fun m => mt (measurableSet_singleton m))
    (fun m => (F (m+1)).val) (fun m => (F (m+1)).property),?_⟩
  intro x i ne
  rcases lt_or_gt_of_ne (sep x i ne) with h|h
  · obtain ⟨j,hj⟩ := sym x i
    have hn := later (v i x) j (by rw [hj]; exact h) (by rw [hj]; exact ne.symm)
    rw [hj] at hn
    exact hn.symm
  exact later x i h ne

end Paper7.Greedy
