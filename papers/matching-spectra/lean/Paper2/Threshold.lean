import Paper2.Models
import Paper2.Completion

noncomputable section
open Classical
namespace Paper2
open Avoidance
variable {d n t : ℕ} [NeZero d]

namespace Forest
/-- Input for the spectrum and minimality arguments in §§10.4–10.6. -/
structure BlockConstruction (F : Forest d n) (t : ℕ) where
  Q : Type
  [monoid : AddCommMonoid Q]
  ι : BoxCone t d →+ Q
  embedding : Function.Injective ι
  μ : Set F.V → Q
  value : ClopenValue μ
  invariant : ∀ r ∈ F.G.pairs, μ r.1 = μ r.2
  left : μ F.G.left = ι (BoxCone.total t d)
  right : μ F.G.leftᶜ = 2 • ι (BoxCone.total t d)
  Y : Set F.V
  Z : Set F.V
  hy : IsClopen Y
  hz : IsClopen Z
  nonempty : Z.Nonempty
  disjoint : Disjoint Y Z
  cover : F.G.leftᶜ = Y ∪ Z
  identity : F.G.Route (Graph.stack F.G.left 1) (Graph.stack Y 1)
  meet : ∀ x, ∃ y ∈ F.G.left, F.G.graph.Reachable x y
  returns : ∀ y ∈ F.G.left, F.G.left ⊆ closure {v | F.G.graph.Reachable y v}
  blocks : BlockData F.G t d

attribute [instance] BlockConstruction.monoid

theorem BlockConstruction.threshold {F : Forest d n} (B : F.BlockConstruction t)
    (ht : 2 ≤ t) (hd : 2 * t - 1 ≤ d) : F.Threshold t := by
  have hm := Graph.minimal_of_central B.meet B.returns
  have hp := hm.no_prob_of_extra_sheet F.regular (by omega) B.hy B.hz B.nonempty
    B.disjoint B.cover B.identity
  have hs := Graph.theorem6_of_blocks ht hd B.blocks B.ι B.embedding B.value B.invariant
    B.left B.right
  exact ⟨hm,hp,hs.1,hs.2⟩

theorem BlockConstruction.asymmetric {F : Forest d n} (B : F.BlockConstruction 2)
    (hd : 5 ≤ d) (hz : F.G.Route (Graph.stack F.G.left 1) (Graph.stack B.Z 1)) :
    F.Threshold 2 ∧ F.G.ProperlyInfinite F.G.leftᶜ ∧ ¬ F.G.ProperlyInfinite F.G.left := by
  have h := B.threshold le_rfl (by omega)
  have e : Graph.stack F.G.leftᶜ 1 = Graph.stack B.Y 1 + Graph.stack B.Z 1 := by
    rw [B.cover]
    funext x
    by_cases hx : x ∈ B.Y
    · simp [Graph.stack,hx,Set.disjoint_left.mp B.disjoint hx]
    · simp [Graph.stack,hx]
  have hr : F.G.Route (Graph.stack F.G.leftᶜ 1) (Graph.stack F.G.left 2) := by
    rw [e,Graph.stack_add F.G.left 1 1]
    exact (B.identity.add hz).symm
  refine ⟨h, Graph.one_side F.regular (by omega) hr ?_ ?_ ?_⟩
  · change 2 ∈ (F.G.clopenSpectrum : Set ℕ)
    rw [h.clopen]
    simp
  · change 3 ∈ (F.G.clopenSpectrum : Set ℕ)
    rw [h.clopen]
    simp
  · change 1 ∉ (F.G.wordSpectrum : Set ℕ)
    rw [h.words]
    simp

end Forest

/-- Theorem 6 conditional on construction of the valued forest and its blocks. -/
theorem threshold_of_construction (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d)
    (h : ∃ n, ∃ F : Forest d n, Nonempty (F.BlockConstruction t)) :
    ThresholdExistence d t := by
  obtain ⟨n,F,⟨B⟩⟩ := h
  exact ⟨n,F,B.threshold ht (by omega)⟩

end Paper2
