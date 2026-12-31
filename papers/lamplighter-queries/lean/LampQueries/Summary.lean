import LampQueries.Corollary

/-! # §1. Both directions of the main theorem, with witnesses on the same group -/
open scoped Classical
noncomputable section
namespace LampQueries

/-- All three lower bounds, including one fixed balanced threshold,
and the upper rule for every modulus. -/
theorem theorem1 {δ : ℝ} (pos : 0 < δ) :
    (∀ n : ℕ, n = ⌊1/(2048*δ)⌋₊ → 4 ≤ n →
      (∀ m : ℕ, 2 ≤ m → ∀ p : X → Fin m, Cyclic p δ → Lower n p) ∧
      ∀ u, Rank u δ → Lower n u ∧
        ∃ k, |ν.real (upper u k)-1/2| ≤ δ/2 ∧ Lower n (predBit k ∘ u)) ∧
    (δ ≤ 1 → ∃ (u : X → ℤ) (F : Finset W),
      Reads F u ∧ Correct u δ ∧ Rank u δ ∧
      (∀ m : ℕ, ∀ hm : 2 ≤ m, Cyclic (modOut hm ∘ u) δ ∧ Reads F (modOut hm ∘ u)) ∧
      Real.log F.card ≤ 48/δ * Real.log (2/δ) ∧
      ∀ v ∈ F, (wordLength v:ℝ) ≤ 2352/δ^2) :=
  ⟨fun _ hn h => ⟨fun _ hm _ c => theorem1_cyclic c hm pos hn h,
    fun _ r => theorem1_rank r pos hn h⟩,theorem1_upper pos⟩

namespace Box

/-- Even across the entire four-window union, equality of two
addresses forces equality of the locations and the bit indices. -/
theorem separate {N k l : ℕ} {s t' g h : W} (a : s = 1 ∨ Moves s)
    (b : t' = 1 ∨ Moves t') (x : g ∈ window N s) (y : h ∈ window N t')
    (e : address N g k = address N h l) : g = h ∧ k = l := by
  have read := recorded k a x
  rw [e,recorded l b y] at read
  have eq : k = l := by omega
  rw [eq] at e
  exact ⟨mul_right_cancel e,eq⟩

end Box
end LampQueries
