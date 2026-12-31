import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions.SumProd

/-! §4.3. Intrinsic tower relations. The final condition says a chart
base meets each class at most once. A compact zero-dimensional space
admits a finite clopen tower partition for every such relation. -/

namespace Paper9

variable {X : Type} [TopologicalSpace X]

structure AFTower (R : X → X → Prop) : Prop where
  equiv : Equivalence R
  closed : IsClosed {p : X × X | R p.1 p.2}
  moves : ∀ x y, R x y → ∃ h : X ≃ₜ X, h x = y ∧ ∀ z, R z (h z)
  separated : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, R a b → a = b

def IsAF (R : X → X → Prop) : Prop :=
  ∃ E : ℕ → X → X → Prop, (∀ n, AFTower (E n)) ∧
    (∀ n x y, E n x y → E (n+1) x y) ∧ ∀ x y, R x y ↔ ∃ n, E n x y

end Paper9
