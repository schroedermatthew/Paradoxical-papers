import Paper8.FiniteKernel
import Paper8.Invariant
import Paper8.TowerIndex
import Paper8.TowerLifts

/-! The tower and finite-kernel consequences of the uniform multiplicity
dichotomy. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

theorem Expansion.not_leftFolner {Q : Type} [Group Q] (h : Expansion Q) : ¬ LeftFolner Q := by
  intro ham
  obtain ⟨T,ht⟩ := h 2
  obtain ⟨E,_,he⟩ := ham (insert 1 T) (by simp) 1 zero_lt_one
  have hs : T*E ⊆ insert 1 T * E := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    exact mem_mul.mpr ⟨y,mem_insert_of_mem hy,z,hz,rfl⟩
  have hle : (2:ℝ) * E.card ≤ ((insert 1 T * E).card : ℝ) := by
    exact_mod_cast (ht E).trans (card_le_card hs)
  linarith

/-- The infinite quotient is part of the paper's definition of having towers. -/
theorem Towers.nonamenable {Q : Type} [Group Q] [Infinite Q] {p : ℕ}
    (t : Towers Q p) : ¬ LeftFolner Q :=
  t.expansion.not_leftFolner

/-- Theorem A(a), finite kernel. The proof uses Theorem C via the uniform
fiber bound, and needs no growth or label-counting argument in the kernel. -/
theorem theoremA_finite {G Q X : Type} [Group G] [Group Q] [Infinite Q]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] (π : G →* Q)
    (hsurj : Function.Surjective π) [Finite π.ker] (hmin : MulAction.IsMinimal G X)
    (ha : TopologicallyAmenable G X) (hn : NoInvariantProbability G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p) {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    Compares G V := by
  let : Infinite X := hn.infinite
  obtain ⟨p,hp,t⟩ := ht
  exact theoremA_finite_kernel π hsurj hmin ha hp t hv hne

end Paper8
