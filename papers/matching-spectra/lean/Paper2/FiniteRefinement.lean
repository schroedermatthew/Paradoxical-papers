import Paper2.Refinement

/-!
# From two-by-two refinement to finite refinement (§10.1)

For two rows, split off one column at a time. Then treat the sum
of all remaining rows as a single row and repeat. Conicality handles
the empty lists, without any cancellation hypothesis.
-/

namespace Paper2

variable {M : Type} [AddCommMonoid M]

private theorem two_rows
    (hc : ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0)
    (h : ∀ a b c d : M, a + b = c + d →
      ∃ w x y z : M, w + x = a ∧ y + z = b ∧ w + y = c ∧ x + z = d)
    {n : ℕ} (a b : M) (c : Fin n → M) (he : a + b = ∑ j, c j) :
    ∃ f g : Fin n → M,
      (∑ j, f j) = a ∧ (∑ j, g j) = b ∧ ∀ j, f j + g j = c j := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hc _ _ (by simpa using he : a + b = 0)
    exact ⟨0, 0, by simp, by simp, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at he
    obtain ⟨w, x, y, z, ha, hb, h₀, ht⟩ := h _ _ _ _ he
    obtain ⟨f, g, hf, hg, hfg⟩ := ih x z (fun j => c j.succ) ht
    refine ⟨Fin.cons w f, Fin.cons y g, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simpa [hf] using ha
    · rw [Fin.sum_univ_succ]
      simpa [hg] using hb
    · intro j
      cases j using Fin.cases with
      | zero => simpa using h₀
      | succ j => simpa using hfg j

private theorem finite_rows
    (hc : ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0)
    (h : ∀ a b c d : M, a + b = c + d →
      ∃ w x y z : M, w + x = a ∧ y + z = b ∧ w + y = c ∧ x + z = d)
    {m n : ℕ} (a : Fin m → M) (b : Fin n → M) (he : ∑ i, a i = ∑ j, b j) :
    ∃ R : Fin m → Fin n → M,
      (∀ i, ∑ j, R i j = a i) ∧ ∀ j, ∑ i, R i j = b j := by
  classical
  induction m generalizing b with
  | zero =>
    refine ⟨0, fun i => Fin.elim0 i, fun j => ?_⟩
    have hb : ∑ l, b l = 0 := by simpa using he.symm
    have hz := (hc _ _ ((Finset.add_sum_erase _ b (Finset.mem_univ j)).trans hb)).1
    simp [hz]
  | succ m ih =>
    rw [Fin.sum_univ_succ] at he
    obtain ⟨f, g, hf, hg, hfg⟩ := two_rows hc h _ _ b he
    obtain ⟨R, hrow, hcol⟩ := ih (fun i => a i.succ) g hg.symm
    refine ⟨Fin.cons f R, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hf
      | succ i => simpa using hrow i
    · intro j
      rw [Fin.sum_univ_succ]
      simpa [hcol] using hfg j

/-- The ordinary square refinement axiom suffices for the finite-list
form used throughout the cone construction. -/
theorem refines_of_square
    (hc : ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0)
    (h : ∀ a b c d : M, a + b = c + d →
      ∃ w x y z : M, w + x = a ∧ y + z = b ∧ w + y = c ∧ x + z = d) :
    Refines M := by
  intro I J _ _ a b he
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  obtain ⟨R, hrow, hcol⟩ := finite_rows hc h (a ∘ e.symm) (b ∘ f.symm)
    ((e.symm.sum_comp a).trans (he.trans (f.symm.sum_comp b).symm))
  refine ⟨fun i j => R (e i) (f j), ?_, ?_⟩
  · intro i
    rw [f.sum_comp (R (e i)), hrow]
    simp
  · intro j
    rw [e.sum_comp (fun i => R i (f j)), hcol]
    simp

end Paper2

