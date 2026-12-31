import Mathlib.Data.Fin.VecNotation
import Paper2.Obstruction

/-! Paper 2, §§1.1 and 3. Rescaling loads, numbering slots and testing two rows. -/

namespace Paper2

/-- §1.1. Dividing the integer loads by a common positive denominator gives
exactly the fractional perfect matchings on that grid. -/
theorem Graph.perfect_iff_fractions {V I : Type*} [TopologicalSpace V] [Fintype I]
    {G : Graph V I} {w : V → I → ℕ} {k : ℕ} (hk : 0 < k) :
    G.Perfect w k ↔ G.Valid (fun x i => (w x i : ℚ) / k) ∧
      (∀ x i, w x i ≤ k) ∧ (∀ x, ∑ i, (w x i : ℚ) / k = 1) := by
  have hn : (k : ℚ) ≠ 0 := by positivity
  have ht (x : V) : (∑ i, (w x i : ℚ) / k) = 1 ↔ ∑ i, w x i = k := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_eq_iff hn, one_mul, ← Nat.cast_sum, Nat.cast_inj]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, h.bound, fun x => (ht x).2 (h.total x)⟩
    · intro x i hi
      simp [h.off x i hi]
    · intro x i hi
      rw [h.symm x i hi]
  · rintro ⟨h, _, hsum⟩
    refine ⟨⟨?_, ?_⟩, fun x => (ht x).1 (hsum x)⟩
    · intro x i hi
      simpa [div_eq_zero_iff, hn] using h.off x i hi
    · intro x i hi
      exact_mod_cast (div_left_inj₀ hn).mp (h.symm x i hi)

/-- §1.1. Each table numbers exactly the slots of its load row. Using zero-based
indices, copies 0 and 1 on color 0 pair with copies 1 and 2, respectively. -/
theorem slot_example :
    let u : Fin 3 → ℕ := ![2, 0, 1]
    let v : Fin 3 → ℕ := ![2, 1, 0]
    let a : Fin 3 → Fin 3 × ℕ := ![(0, 0), (0, 1), (2, 0)]
    let b : Fin 3 → Fin 3 × ℕ := ![(1, 0), (0, 0), (0, 1)]
    (∀ i j, j < u i ↔ ∃ t, a t = (i, j)) ∧
    (∀ i j, j < v i ↔ ∃ t, b t = (i, j)) ∧
    Function.Injective a ∧ Function.Injective b ∧
    (∀ s t, a s = b t ↔ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.forall_fin_succ, Fin.exists_fin_succ]
    constructor <;> intro j <;> omega
  · simp [Fin.forall_fin_succ, Fin.exists_fin_succ]
    constructor <;> intro j <;> omega
  · unfold Function.Injective
    decide

/-- §3. Test the rows (6,0,0,0) and (3,3,0,0). The second excludes odd counts. -/
theorem four_six_rows {f : (Unit → ℕ) → ℕ} {k : ℕ}
    (h : RowEquations 4 (fun _ => 6) f k) :
    f (fun _ => 6) + 3 * f 0 = k ∧ 2 * f (fun _ => 3) + 2 * f 0 = k ∧ k % 2 = 0 := by
  have h₁ := h ![fun _ => 6, 0, 0, 0] (by simp [Fin.sum_univ_succ])
  have h₂ := h ![fun _ => 3, fun _ => 3, 0, 0] (by
    funext i
    simp [Fin.sum_univ_succ])
  simp [Fin.sum_univ_succ] at h₁ h₂
  omega

end Paper2
