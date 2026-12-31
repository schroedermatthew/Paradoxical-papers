import Paper8.TowerDefs

/-! Section 3, equation (6). Simultaneous families of towers. -/

open Finset
noncomputable section
namespace Paper8

variable {Q : Type} [Group Q] [Infinite Q]

/-- Avoid finitely many forbidden shifts at each stage. -/
lemma translate_apart (E : Finset Q) (n : ℕ) :
    ∃ t : Fin n → Q, ∀ (i j : Fin n) (e f : E),
      e.val * t i = f.val * t j → i = j := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    let bad (s : E × E × Fin n) := s.1.val⁻¹ * (s.2.1.val * t s.2.2)
    obtain ⟨a, ha⟩ := (Set.finite_range bad).exists_notMem
    have ne (e f : E) (i : Fin n) : e.val * a ≠ f.val * t i := by
      intro h
      exact ha ⟨(e,f,i), inv_mul_eq_iff_eq_mul.mpr h.symm⟩
    refine ⟨Fin.cons a t, ?_⟩
    intro i j e f h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (ne e f _ h).elim
    · exact (ne f e _ h.symm).elim
    · exact congrArg Fin.succ (ht _ _ e f h)

/-- Each source index gets its own cover. The disjointness conclusion
holds across all source indices and all three labels simultaneously. -/
theorem Towers.families {p : ℕ} (t : Towers Q p) (E : Finset Q)
    (J : Type) [Fintype J] :
    ∃ (B : J × Fin p → Set Q) (q : J × Fin p → Q),
      (∀ i j (e f : E) x y, x ∈ B i → y ∈ B j →
        e.val * x = f.val * y → i = j ∧ e = f) ∧
      ∀ j z, ∃ i, (q (j,i))⁻¹ * z ∈ B (j,i) := by
  classical
  obtain ⟨s, hs⟩ := translate_apart E (Fintype.card J)
  let r (j : J) := s (Fintype.equivFin J j)
  let F := univ.image (fun a : E × J => a.1.val * r a.2)
  have mem (e : E) (j : J) : e.val * r j ∈ F := mem_image_of_mem _ (mem_univ (e,j))
  obtain ⟨A, u, sep, cov⟩ := t F
  let B (v : J × Fin p) := {x : Q | (r v.1)⁻¹ * x ∈ A v.2}
  refine ⟨B, fun v => u v.2 * (r v.1)⁻¹, ?_, ?_⟩
  · rintro ⟨j,i⟩ ⟨k,l⟩ e f x y hx hy h
    obtain ⟨he, hi⟩ := sep _ (mem e j) _ (mem f k) i l ((r j)⁻¹*x) hx ((r k)⁻¹*y) hy
      (by simpa only [mul_assoc, mul_inv_cancel_left] using h)
    have hj := (Fintype.equivFin J).injective (hs _ _ e f he)
    subst k
    exact ⟨Prod.ext rfl hi, Subtype.ext (mul_right_cancel he)⟩
  · intro j z
    obtain ⟨i,x,hx,hz⟩ := cov z
    refine ⟨i, ?_⟩
    change (r j)⁻¹ * ((u i * (r j)⁻¹)⁻¹ * z) ∈ A i
    rwa [← hz, mul_inv_rev, inv_inv, mul_assoc (r j), inv_mul_cancel_left,
      inv_mul_cancel_left]

end Paper8
