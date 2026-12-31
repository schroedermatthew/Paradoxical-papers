import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction

/-! Sections 1 and 3. Towers, topological amenability and comparison.
All translates use left actions. The equivariance defect is the ℓ¹ norm
after the change of summation index h ↦ g h. -/

noncomputable section
namespace Paper8

def Towers (Q : Type) [Group Q] (p : ℕ) : Prop :=
  ∀ E : Finset Q, ∃ (B : Fin p → Set Q) (q : Fin p → Q),
    (∀ e ∈ E, ∀ f ∈ E, ∀ i j, ∀ x ∈ B i, ∀ y ∈ B j, e*x = f*y → e = f ∧ i = j) ∧
    ∀ z : Q, ∃ i, ∃ x ∈ B i, q i * x = z

def TopologicallyAmenable (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] : Prop :=
  ∀ (L : Finset Γ) (δ : ℝ), 0 < δ → ∃ μ : X → lp (fun _ : Γ => ℝ) 1,
    Continuous μ ∧ (∀ x h, 0 ≤ μ x h) ∧ (∀ x, ∑' h, μ x h = 1) ∧
    ∀ g ∈ L, ∀ x : X, (∑' h : Γ, |μ (g • x) (g*h) - μ x h|) < δ

/-- The entire space can be covered by finitely many open pieces whose
images under their assigned moves are disjoint subsets of V. -/
def Compares (Γ : Type) {X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    (V : Set X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → Set X) (g : I → Γ),
    (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    (∀ i x, x ∈ U i → g i • x ∈ V) ∧
    ∀ i j x y, x ∈ U i → y ∈ U j → g i • x = g j • y → i = j

end Paper8
