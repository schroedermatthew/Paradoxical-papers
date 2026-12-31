import Paper5.Threshold

/-! # §3.3. The period of a prescribed spectrum -/
namespace Paper5

/-- Apply Theorem A(b) at large copy counts, where the test applies. -/
theorem period_of_spectrum {Γ X : Type} [Group Γ] [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {q k : ℕ} (hk : 0 < k) (step : Equidecomp Γ X q (q+k))
    (test : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → Equidecomp Γ X i j → (k : ℤ) ∣ (j : ℤ) - i) :
    period Γ X = k := by
  let p := period Γ X
  have hd : p ∣ k := by simpa [p,Int.natCast_dvd_natCast] using step.dvd
  have hp := Nat.pos_of_dvd_of_pos hd hk
  obtain ⟨n, hn, spec⟩ := theoremA_b hp
  have hn' : 1 ≤ n := hn.1.1
  have eq : Equidecomp Γ X n (n+p) := by
    apply (spec _ _ hn' (by omega) (by omega)).mpr
    exact ⟨le_rfl, by omega, by simp [p]⟩
  apply Nat.dvd_antisymm hd
  simpa [p,Int.natCast_dvd_natCast] using test _ _ hn' (by omega) (by omega) eq

end Paper5
