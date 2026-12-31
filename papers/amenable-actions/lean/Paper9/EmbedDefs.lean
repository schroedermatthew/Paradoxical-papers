import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Constructions

/-! §§1.3 and 8. Eventual equality of binary strings, continuous
embeddings of relations and the two approximation hypotheses. -/

namespace Paper9

def E0 (x y : ℕ → Bool) : Prop := ∃ n : ℕ, ∀ j ≥ n, x j = y j

def EmbedsE0 {X : Type} [TopologicalSpace X] (E : X → X → Prop) : Prop :=
  ∃ f : X → ℕ → Bool, Continuous f ∧ Function.Injective f ∧
    ∀ x y, E x y ↔ E0 (f x) (f y)

namespace Embed
variable {X : Type}

def Orbit (G : Type) [Group G] [MulAction G X] (x y : X) : Prop := ∃ g : G, g • x = y

def Bounded (G : Type) [Group G] [MulAction G X] (s : X → X) : Prop :=
  ∃ D : Finset G, ∀ x, ∃ g ∈ D, g • x = s x

def Agreement (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ s : ℕ → X → X, (∀ n, Continuous (s n)) ∧ (∀ n, Bounded G (s n)) ∧
    ∀ x y, Orbit G x y → ∃ n : ℕ, ∀ j ≥ n, s j x = s j y

/-- Property (Q) of §8.2. -/
def PropertyQ (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ (F : ℕ → X → X → Prop) (J : ℕ → Finset G), (∀ n, Equivalence (F n)) ∧
    (∀ n x y, F n x y → ∃ g ∈ J n, g • x = y) ∧
    (∀ n, ∀ g ∈ J n, IsClopen {x | F n x (g • x)}) ∧
    ∀ x y, Orbit G x y → ∃ n : ℕ, ∀ j ≥ n, F j x y

end Embed
end Paper9
