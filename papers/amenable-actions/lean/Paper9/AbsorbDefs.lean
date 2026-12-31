import Paper9.AFHomeomorphism
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! §6. Sparse sets, invariant probabilities, and the statements
of the splitting and sparse extension principles. -/

open Set MeasureTheory
namespace Paper9.Absorb
variable {X : Type}

def sat (R : X → X → Prop) (A : Set X) : Set X := {x | ∃ y ∈ A, R x y}

def Sparse (R : X → X → Prop) (A : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → R x y → x = y

/-- Formula (13), with both endpoints retained. -/
def Supported (E R : X → X → Prop) (A : Set X) : Prop :=
  ∀ ⦃x y⦄, E x y → ¬ R x y → x ∈ sat R A ∧ y ∈ sat R A

/-- §6 uses the equivalent formulation by Borel injections. -/
def Invariant [MeasurableSpace X] (R : X → X → Prop) (μ : Measure X) : Prop :=
  ∀ (A : Set X), MeasurableSet A → ∀ f : A → X, Measurable f →
    Function.Injective f → (∀ x : A, R x (f x)) → μ (range f) = μ A

def Thin [MeasurableSpace X] (R : X → X → Prop) (A : Set X) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → Invariant R μ → μ A = 0

variable [TopologicalSpace X]

structure MinimalAF (R : X → X → Prop) : Prop where
  af : IsAF R
  dense : ∀ x, Dense {y | R x y}

lemma MinimalAF.eqv {R : X → X → Prop} (hr : MinimalAF R) : Equivalence R := by
  obtain ⟨T,ht,inc,exh⟩ := hr.af
  have le {m n : ℕ} (h : m ≤ n) (x y : X) (hxy : T m x y) : T n x y := by
    induction h with
    | refl => exact hxy
    | step _ ih => exact inc _ _ _ ih
  refine ⟨fun x => (exh _ _).mpr ⟨0,(ht 0).equiv.refl x⟩,?_,?_⟩
  · intro x y h
    obtain ⟨i,hi⟩ := (exh _ _).mp h
    exact (exh _ _).mpr ⟨i,(ht i).equiv.symm hi⟩
  · intro x y z h k
    obtain ⟨i,hi⟩ := (exh _ _).mp h
    obtain ⟨j,hj⟩ := (exh _ _).mp k
    exact (exh _ _).mpr ⟨max i j,(ht _).equiv.trans (le (le_max_left _ _) _ _ hi)
      (le (le_max_right _ _) _ _ hj)⟩

/-- Theorem 15, Melleray and Robert's extension theorem. -/
def SparseExtension (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {S : X → X → Prop}, MinimalAF S → ∀ {K L : Set X},
    IsClosed K → IsClosed L → Sparse S K → Sparse S L →
    ∀ h : K ≃ₜ L, ∃ H : X ≃ₜ X, (∀ x : K, H x = h x) ∧
      ∀ x y, S x y ↔ S (H x) (H y)

structure Split [MeasurableSpace X] (R S : X → X → Prop) (Y : Set X) : Prop where
  af : MinimalAF S
  sub : ∀ ⦃x y⦄, S x y → R x y
  sparse : Sparse S Y
  sat_eq : sat R Y = sat S Y
  supported : Supported R S Y
  measures : ∀ μ : Measure X, IsProbabilityMeasure μ → (Invariant S μ ↔ Invariant R μ)

/-- Lemma 12, including the equality of invariant probabilities. -/
def Splitting (X : Type) [TopologicalSpace X] [MeasurableSpace X] : Prop :=
  ∀ {R : X → X → Prop}, MinimalAF R → ∀ {C : Set X},
    IsClosed C → Thin R C → ∃ S, Split R S C

/-- Theorem 9, orbit realization for minimal AF relations. -/
def Realization (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {R : X → X → Prop}, IsAF R → (∀ x, Dense {y | R x y}) → SingleHomeomorphism R

end Paper9.Absorb
