import FOne.Cost
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FOne
variable {G X : Type*} [Group G] [MulAction G X] {m : ℕ}

def hood (S : Finset G) (x : X) : Finset X := S.image (fun g => g • x)

def total (n : ℕ) (P : ℝ) (S : Finset G) (A : X → Tests m)
    (u r : X → Vec m) (a : X → X → Vec m) (x : X) : ℝ :=
  cost n P (hood S) (fun _ _ => 0) A u r a x

def FinObs [MeasurableSpace X] {Y : Type*} (f : X → Y) : Prop :=
  (Set.range f).Finite ∧ ∀ y, MeasurableSet {x | f x = y}

structure Field [MeasurableSpace X] (S : Finset G)
    (u r : X → Vec m) (a : X → X → Vec m) : Prop where
  skew : Skew a
  box : ∀ x i, 0 ≤ u x i ∧ u x i ≤ Real.pi
  mu : FinObs u
  mr : FinObs r
  ma : ∀ g ∈ S, FinObs (fun x => a x (g • x))

def border (S : Finset G) (z : X → X) (x : X) : Prop :=
  ∃ y, Adj S x y ∧ z x ≠ z y

end FOne
