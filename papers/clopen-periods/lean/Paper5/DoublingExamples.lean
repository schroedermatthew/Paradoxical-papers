import Paper5.BoundaryModel

/-! # The three examples following Theorem C (§1.2) -/

namespace Paper5.Scale
open Paper4

variable {Γ Z : Type*} [Group Γ] [TopologicalSpace Z]
  [MulAction Γ Z] [ContinuousConstSMul Γ Z]

/-- Specialize the same classification to the three periods. The four
open or closed pieces work even when no clopen stack doubles. -/
theorem conclusions.doubling_examples (h : conclusions Γ Z) :
    (period Γ Z = 1 → Equidecomp Γ Z 1 2) ∧
    (period Γ Z = 2 → ¬Equidecomp Γ Z 1 2 ∧ Equidecomp Γ Z 2 4) ∧
    (period Γ Z = 0 → ∀ n : ℕ, 0 < n → ¬Equidecomp Γ Z n (2*n)) ∧
    ∃ (s : Fin 2 × Bool → Γ) (P : Fin 2 × Bool → Set Z),
      IsSolution Set.univ Prod.fst s P ∧ ∀ t, (P t).Nonempty ∧ (IsOpen (P t) ∨ IsClosed (P t)) := by
  obtain ⟨_,_,copies,pieces⟩ := h
  refine ⟨fun hp => ?_,fun hp => ?_,fun hp n hn => ?_,pieces 2 le_rfl⟩
  · rw [copies 1 2 le_rfl (by decide),hp]
    decide
  · rw [copies 1 2 le_rfl (by decide),copies 2 4 (by decide) (by decide),hp]
    decide
  · rw [copies n (2*n) hn (by omega),hp,Nat.cast_zero,zero_dvd_iff]
    omega

end Paper5.Scale
