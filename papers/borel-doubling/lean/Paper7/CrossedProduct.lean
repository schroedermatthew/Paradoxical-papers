import Mathlib.Analysis.InnerProductSpace.l2Space
import Paper7.FreeIndependent
import Paper7.RecurrentConsequences

/-! # §7.6. Application of the crossed-product criterion

Use the regular representations at all points of the compact space.
An element is a field in the uniform operator-norm closure of finite
sums of diagonal multipliers times left translations. This description
lets us state precisely the commutative untwisted implication used
from [Lup26, Theorem 5.1], without an axiom about the examples.
-/

noncomputable section
open scoped lp InnerProductSpace
open Paper7.Recurrent
namespace Paper7.Regular

abbrev Hilb (G : Type) := ℓ²(G, ℂ)
abbrev Field (G X : Type) := X → Hilb G →L[ℂ] Hilb G

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

def InReduced (T : Field G X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (a : Fin m → G) (c : Fin m → C(X,ℂ)) (S : Field G X),
    (∀ (x : X) (v : Hilb G) (g : G),
      (S x v) g = ∑ i, c i (g • x) * v ((a i)⁻¹ * g)) ∧
    ∀ x : X, ‖S x - T x‖ < ε

def ProperUnit (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ S T : Field G X, InReduced S ∧ InReduced T ∧
    (∀ x v, ‖S x v‖ = ‖v‖) ∧ (∀ x v, ‖T x v‖ = ‖v‖) ∧
    ∀ x v w, ⟪S x v, T x w⟫_ℂ = 0

/-- The single direction needed from [Lup26], specialized to C(X). -/
def LupiniInput (G : Type) [Group G] : Prop :=
  Countable G → Poles.Independent G →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X],
      ¬ Flow.HasProbability G X → ProperUnit G X

theorem comparison (input : LupiniInput Γ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Paper7.Extension.Data Γ (Y n) (Z n), A.j = Subtype.val ∧
      letI : MeasurableSpace A.K := borel _
      Copies.Spectrum Γ A.K n ∧ ProperUnit Γ A.K ∧ ¬ Packs Γ A.K 2 1 := by
  obtain ⟨A,e,ne,compact,metric,_,_,cont,_,_,_,spec,_⟩ := free_minimal_consequences n hn
  let : MeasurableSpace A.K := borel _
  let : BorelSpace A.K := ⟨rfl⟩
  refine ⟨A,e,spec,input inferInstance Poles.free A.K spec.no_probability,fun p => ?_⟩
  have := (spec.packing 2 1 le_rfl).mp p
  omega

end Paper7.Regular
