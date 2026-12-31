import Paper9.GermResults
import Paper9.GermSwap
import Paper9.DimFinish

/-! Countability in Lemma 6, and the stated inputs and outputs
of Proposition 23 and Corollary 24. -/
open Set TopologicalSpace
namespace Paper9

namespace Germ
theorem lemma6' {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X] {r : X → X → Prop}
    (h : TameInput r) {I : Type} [Finite I] (A : I → Atlas h.tame univ) :
    ∃ T : Atlas h.tame univ, T.Full ∧ (∀ i, ∃ a, Compatible (A i) T a) ∧
      ∃ D : Set (H X), D.Countable ∧ (∀ f ∈ D, ∀ x, T.has f x) ∧
        ∀ x y, r x y → ∃ f ∈ D, f x = y := by
  obtain ⟨T,f,c⟩ := lemma6 h A
  exact ⟨T,f,c,chart_cover f⟩
end Germ

open Embed
variable {G X : Type} [Group G] [Countable G] [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [MulAction G X] [ContinuousConstSMul G X]

theorem proposition23' (D : ℕ → Subgroup G) (le : Monotone D)
    (ex : ∀ g, ∃ n, g ∈ D n)
    (N : ∀ n, Subgroup (D n)) [∀ n, (N n).Normal] [∀ n, Finite (N n)]
    (fixed : ∀ n, ∀ g : D n, ∀ x : X, g.val • x = x → g ∈ N n)
    (p : ∀ n, VirtuallyPolycyclic (D n ⧸ N n)) : PropertyQ G X :=
  proposition23 D le ex N fixed (fun n => theorem22 _ (p n))

theorem corollary24' (h : PropertyQ G X) :
    Agreement G X ∧ EmbedsE0 (Orbit G (X := X)) :=
  ⟨h.agreement (digits X),corollary24 h⟩

end Paper9
