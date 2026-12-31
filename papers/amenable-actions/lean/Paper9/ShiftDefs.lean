import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Constructions

/-! Section 5. Binary shifts and partial equivalence relations. The field
of R is the set of x with R x x. It need not be the entire space. -/

namespace Paper9

def ones (G : Type) : G → Bool := fun _ => true

def binaryShift {G : Type} [Group G] (g : G) (x : G → Bool) (t : G) := x (g⁻¹*t)

def ConditionI (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, ∃ D : Finset G, (∀ d ∈ D, d ∉ H) ∧
    ∀ L : Subgroup G, H < L → ∃ d ∈ D, d ∈ L

def LocallyFiniteGroup (G : Type) [Group G] : Prop :=
  ∀ S : Finset G, (Subgroup.closure (↑S : Set G) : Set G).Finite

structure FiniteClopen {G X : Type} [TopologicalSpace X] (act : G → X → X)
    (R : X → X → Prop) : Prop where
  symm : ∀ ⦃x y⦄, R x y → R y x
  trans : ∀ ⦃x y z⦄, R x y → R y z → R x z
  orbit : ∀ ⦃x y⦄, R x y → ∃ g, act g x = y
  finite : ∀ x, {y | R x y}.Finite
  clopen : ∀ g, IsClopen {x | R x (act g x)}

variable {G : Type} [Group G]

@[simp] theorem binaryShift_one (x : G → Bool) : binaryShift 1 x = x := by
  ext t
  simp [binaryShift]

@[simp] theorem binaryShift_ones (g : G) : binaryShift g (ones G) = ones G := rfl

theorem binaryShift_mul (g h : G) (x : G → Bool) :
    binaryShift (g*h) x = binaryShift g (binaryShift h x) := by
  ext t
  simp [binaryShift,mul_assoc]

theorem continuous_binaryShift (g : G) : Continuous (binaryShift g) :=
  continuous_pi fun t => continuous_apply (g⁻¹*t)

end Paper9
