import FiniteDeadlines.NoChoice
import FiniteDeadlines.Half

/-! # §5. A single action and increasing sequence for countably many schedules -/
noncomputable section
open Filter
namespace FiniteDeadlines
open Clockwork

theorem example8 (μ : ℕ → ℕ → Sample Z) (r : ∀ j, Reiter (μ j)) :
    ∃ B : Plan, Free Z B.X ∧ Tower Z B.stage ∧
      (∀ n, Admissible Z (B.stage n)) ∧
      (∀ x j q, 1/2 ≤ entry q (μ j) B.stage x) ∧
      (∀ x q, entry q uniform B.stage x = 1/2) ∧
      (∀ x y : B.X, B.unionR x y ↔ ∃ n, B.stage n x y) ∧
      (∀ y : B.X, (cell B.unionR y).Finite) ∧
      (∀ x y : B.X, ∀ σ : ℕ → Sample Z, Reiter σ →
        Tendsto (fun n => (σ n).mass x (cell B.unionR y)) atTop (nhds 0)) ∧
      ∀ S : Set B.X, MeasurableSet S → (∀ x : B.X, ∃ g : Z, g • x ∈ S) →
        ¬ ∀ x, (cell B.unionR '' {y | y ∈ S ∧ MulAction.orbitRel Z B.X y x}).Finite := by
  let u : ℕ → ℕ → Sample Z := fun j => Nat.casesOn j uniform μ
  have thin : ∀ j, Light (u j) := by
    rintro (_|j)
    · exact light_uniform
    exact light (r j)
  obtain ⟨B,w⟩ := plan u thin
  exact ⟨B,fun x => Plan.free x,B.stage_tower,fun n => B.bounded _,
    fun x j q => Plan.half w x (j+1) q,
    fun x q => le_antisymm (Plan.uniform_ceiling x q) (Plan.half w x 0 q),
    fun _ _ => Iff.rfl,Plan.finite_union,fun x y σ h => Plan.zero_class (light h) x y,
    B.no_selection⟩

end FiniteDeadlines
