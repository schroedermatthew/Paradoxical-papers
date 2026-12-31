import Paper7.AutoLabels
import Paper7.AutoRegular
import Paper7.AutoOrbit

/-!
# Paper 7, §9.1. Borel traversal and regularity of both directions
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {G X I : Type} [Group G] [MulAction G X]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A choice of words of length at most four, Borel on the whole space and
a limit of locally constant choices in the zero-dimensional case. -/
def Routed (g : I → X ≃ X) (f : X → X) : Prop :=
  ∃ w : X → List (Letter I), Regular w ∧ (∀ x, (w x).length ≤ 4) ∧
    ∀ x, read g (w x) x = f x

/-- The two directions have regular words and every forward orbit is infinite. -/
def Traversal (g : I → X ≃ X) (F : X ≃ᵐ X) : Prop :=
  Routed g F ∧ Routed g F.symm ∧
  ∀ x, (Set.range (fun n : ℕ => F^[n] x)).Infinite

variable [Fintype I] [LinearOrder I]

namespace Ranked

variable (D : Ranked I X) (hg : ∀ i, Continuous (D.g i))
    (hg' : ∀ i, Continuous (D.g i).symm) (ha : Regular D.a)

include hg hg' ha

theorem regular_color : Regular D.color := by
  refine ⟨D.color_borel (fun i => (hg i).measurable)
    (fun i => (hg' i).measurable) ha.1,?_⟩
  intro hz
  obtain ⟨u,hu,he⟩ := ha.2 hz
  exact ⟨D.trial u,D.trial_local hg hg' hu,D.trial_limit u he⟩

theorem regular_word : Regular D.tree.word := by
  have hc := D.regular_color hg hg' ha
  refine ⟨words_borel D.g (fun i => (hg i).measurable)
    (fun i => (hg' i).measurable) ha.1 hc.1,?_⟩
  intro hz
  obtain ⟨u,hu,he⟩ := ha.2 hz
  obtain ⟨v,hv,hv'⟩ := hc.2 hz
  exact ⟨fun n => words D.g (u n) (v n),fun n => words_local D.g hg hg' (hu n) (hv n),
    words_limit D.g he hv'⟩

theorem regular_inverse_word : Regular D.tree.rev.word := by
  have hc : Regular (fun x => 2 - D.color x) := (D.regular_color hg hg' ha).comp (fun k => 2 - k)
  refine ⟨words_borel D.g (fun i => (hg i).measurable)
    (fun i => (hg' i).measurable) ha.1 hc.1,?_⟩
  intro hz
  obtain ⟨u,hu,he⟩ := ha.2 hz
  obtain ⟨v,hv,hv'⟩ := hc.2 hz
  exact ⟨fun n => words D.g (u n) (v n),fun n => words_local D.g hg hg' (hu n) (hv n),
    words_limit D.g he hv'⟩

theorem measurable_next : Measurable D.tree.next := by
  have h := read_choice D.g (fun i => (hg i).measurable)
    (fun i => (hg' i).measurable) (D.regular_word hg hg' ha).1
  rwa [show (fun x => read D.g (D.tree.word x) x) = D.tree.next from
    funext D.tree.read_word] at h

theorem measurable_previous : Measurable D.tree.rev.next := by
  have h := read_choice D.g (fun i => (hg i).measurable)
    (fun i => (hg' i).measurable) (D.regular_inverse_word hg hg' ha).1
  rwa [show (fun x => read D.g (D.tree.rev.word x) x) = D.tree.rev.next from
    funext D.tree.rev.read_word] at h

/-- The Borel automorphism attached to an ordered parent forest. -/
theorem traversal : ∃ F : X ≃ᵐ X, Traversal D.g F := by
  let F : X ≃ᵐ X :=
    { toEquiv := D.tree.automorphism
      measurable_toFun := D.measurable_next hg hg' ha
      measurable_invFun := D.measurable_previous hg hg' ha }
  exact ⟨F,⟨D.tree.word,D.regular_word hg hg' ha,D.tree.word_length,D.tree.read_word⟩,
    ⟨D.tree.rev.word,D.regular_inverse_word hg hg' ha,
      D.tree.rev.word_length,D.tree.rev.read_word⟩,D.tree.infinite_orbit⟩

end Ranked

omit [LinearOrder I] in
/-- Apply the traversal to a ranked family of group moves. -/
theorem traversal_of_rank [ContinuousConstSMul G X] (s : I → G) (a : X → I) (r : X → ℕ)
    (ha : Regular a) (hr : ∀ x, r x < r (parent (moves s) a x)) :
    ∃ F : X ≃ᵐ X, Traversal (moves s) F := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let D : Ranked I X := ⟨moves s,a,r,hr⟩
  exact D.traversal (fun i => continuous_const_smul (s i))
    (fun i => continuous_const_smul (s i)⁻¹) ha

end Paper7.Auto

