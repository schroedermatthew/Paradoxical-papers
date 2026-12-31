import Paper5.BoundaryExample

/-!
# Paper 5, §3.3. Threshold one in the proof from Ara and Exel

At rank `k + 1`, the cylinders of §3.2 already give the first equality.
Theorem A(b) and the residue charge determine the full spectrum.
-/

namespace Paper5.Boundary

open Paper4

/-- The empty stack cannot be equidecomposed with a nonempty stack. -/
private theorem source_pos {Γ X : Type} [Group Γ] [TopologicalSpace X] [Nonempty X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] {i j : ℕ} (ne : i ≠ j)
    (h : Equidecomp Γ X i j) : 1 ≤ i := by
  by_contra hn
  obtain rfl : i = 0 := by omega
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨J, _, U, g, _, _, right⟩ := h
  have bad := right x ⟨0, by omega⟩
  simp [stack] at bad

/-- Proposition 2, the case `q = 1` in the second proof. The free boundary
at rank `k + 1` has period `k` and every positive count is above threshold. -/
theorem proposition2_one {k : ℕ} (hk : 0 < k) :
    period (FreeGroup (Fin (k+1))) (ends (Fin (k+1))) = k ∧
    ∀ i j : ℕ, i ≠ j → (Equidecomp (FreeGroup (Fin (k+1))) (ends (Fin (k+1))) i j ↔
      1 ≤ i ∧ 1 ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i) := by
  have hp : period (FreeGroup (Fin (k+1))) (ends (Fin (k+1))) = k := by
    simp [period_ends]
  have step : Equidecomp (FreeGroup (Fin (k+1))) (ends (Fin (k+1))) 1 (1+k) := by
    simpa [Nat.add_comm] using equidecomp (Fin (k+1))
  obtain ⟨q, least, spectrum⟩ := theoremA_b (hp.symm ▸ hk : 0 <
    period (FreeGroup (Fin (k+1))) (ends (Fin (k+1))))
  have upper := least.2 (show Changes (FreeGroup (Fin (k+1))) (ends (Fin (k+1))) 1 from
    ⟨le_rfl, k, hk, step⟩)
  have lower : 1 ≤ q := least.1.1
  obtain rfl : q = 1 := le_antisymm upper lower
  rw [hp] at spectrum
  refine ⟨hp, fun i j ne => ⟨fun h => ?_, fun h => (spectrum i j h.1 h.2.1 ne).mpr h⟩⟩
  exact (spectrum i j (source_pos ne h) (source_pos ne.symm h.symm) ne).mp h

end Paper5.Boundary
