import Paper9.AbsorbSplit
import Paper9.AbsorbCollect
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Algebra.Group.Defs

/-! §7. A G-tower is a tower whose chart at any pair agrees
locally with a group element. Capture is a pointwise requirement.
Uniform smallness is tested against every invariant probability. -/

open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb Embed

variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]

structure GTower (G : Type) [Group G] [MulAction G X] (R : X → X → Prop) : Prop where
  tower : AFTower R
  local_move : ∀ ⦃x y⦄, R x y → ∃ g : G, g • x = y ∧ ∀ᶠ z in 𝓝 x, R z (g • z)

def Captures (R : X → X → Prop) (T : Finset G) (x : X) : Prop :=
  ∀ g ∈ T, R x (g • x)

variable [MeasurableSpace X]

def Miss (R : X → X → Prop) (T : Finset G) (δ : ℝ) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    μ {x | ¬ Captures R T x} < ENNReal.ofReal δ

def Boundary (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    ∀ g : G, μ (frontier {x | g • x = x}) = 0

/-- The uniform capture conclusion of Lemma 17. -/
def Capture (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ T : Finset G, ∀ δ : ℝ, 0 < δ → ∃ R : X → X → Prop, GTower G R ∧ Miss R T δ

omit [MeasurableSpace X] in
lemma diagonal : GTower G (Eq : X → X → Prop) := by
  refine ⟨⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,isClosed_eq continuous_fst continuous_snd,
    fun x y h => ⟨Homeomorph.refl _,h,fun _ => rfl⟩,
    fun _ => ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ _ h => h⟩⟩,?_⟩
  rintro x _ rfl
  exact ⟨1,one_smul _ _,Eventually.of_forall fun _ => (one_smul _ _).symm⟩

omit [MetricSpace X] [MeasurableSpace X] in
lemma orbit_eqv (G : Type) [Group G] [MulAction G X] : Equivalence (Orbit G (X := X)) := by
  refine ⟨fun x => ⟨1,one_smul G x⟩,?_,?_⟩
  · rintro x _ ⟨g,rfl⟩
    exact ⟨g⁻¹,inv_smul_smul _ _⟩
  · rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h*g,mul_smul _ _ _⟩

end Paper9.Tower
