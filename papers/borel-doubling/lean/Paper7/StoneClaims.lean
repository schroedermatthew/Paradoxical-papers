import Paper7.StonePack
import Paper7.StoneAmenability
import Paper7.ExceptionalDensity

/-! # Paper 7, §2.3. The two conclusions and the comparison input

The exceptional piece may have the same label as another piece. Keeping
it separate preserves the asserted descriptive complexity.
-/

noncomputable section
open Function Set Classical TopologicalSpace
namespace Paper7.Stone

def Comparison (G : Type) [Group G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] [MulAction G X]
    [ContinuousConstSMul G X], Amenable G X → ∀ B : Set X, IsClopen B →
    ∀ i j : ℕ, 1 ≤ j → Pack G B (3*i) (2*j) → Pack G B i j

def Fine (G : Type) (K : Type) [Group G] [MulAction G K] [TopologicalSpace K]
    (m : ℕ) : Prop :=
  ∃ (D : Set K) (u : G × Fin m) (l : K → G × Fin m),
    Exceptional.ClosedUnion D ∧ (∀ x ∈ D, l x = u) ∧ (range l).Finite ∧
    (∀ t, IsGδ (Dᶜ ∩ {x | l x = t})) ∧
    Bijective (fun x => ((l x).1 • x,(l x).2))

def Rearrange (G : Type) {K : Type} [Group G] [MulAction G K] [MeasurableSpace K]
    (A : Set K) (i j : ℕ) : Prop :=
  ∃ l : Code G K i j, (range l).Finite ∧
    (∀ a t, MeasurableSet {x | l (x,a) = t}) ∧
    BijOn (dispatch l) (A ×ˢ univ) (A ×ˢ univ)

end Paper7.Stone
