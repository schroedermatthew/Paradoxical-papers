import Paper2.Splitting

/-! Equal pieces and their clopen values in §§4 and 10.3. -/
namespace Paper2.Cells
open Avoidance
variable {X Q : Type*} [TopologicalSpace X]

def value (μ : Set X → Q) (A : Set X) (D : Set A) : Q := μ (Subtype.val '' D)

def EqualCells (μ : Set X → Q) : Prop :=
  ∀ D : Set X, IsClopen D → D.Nonempty → ∀ n : ℕ, 0 < n →
  ∃ P : Fin n → Set X, (∀ i, IsClopen (P i) ∧ (P i).Nonempty) ∧
    Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = D ∧
    ∀ i j, μ (P i) = μ (P j)

def Homogeneous (μ : Set X → Q) : Prop :=
  ∀ A B : Set X, IsClopen A → IsClopen B → A.Nonempty → B.Nonempty → μ A = μ B →
    ∃ f : A ≃ₜ B, ∀ U, IsClopen U → value μ A U = value μ B (f '' U)

def Tagged [AddCommMonoid Q] (μ : Set X → Q) : Prop :=
  ∀ D : Set X, IsClopen D → D.Nonempty → ∀ n : ℕ, 0 < n →
    ∃ R : Set X, IsClopen R ∧ R.Nonempty ∧ ClopenValue (value μ R) ∧
      ∃ f : (R × Fin n) ≃ₜ D, ∀ U, IsClopen U →
        taggedValue (value μ R) U = value μ D (f '' U)

end Paper2.Cells
