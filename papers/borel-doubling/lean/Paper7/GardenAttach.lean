import Paper7.GardenPlan
import Paper7.BranchPlay
import Paper7.Orchard

/-! # Paper 7, §13.2. Responses on the reserved edges -/

open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Classical
namespace Paper7.TreeGame.Garden.Plan
variable {n K : ℕ} [NeZero n]

theorem attach (L : Plan n K) (P : Coloring n) (p : EdgeField n)
    (hd : ∀ x, 0 ≤ div p x) (a : X n → ℕ) (hg : GraphDistance turn a)
    (win : ∀ r c, Inside r (Goal (score p) (nearDist a) r c K))
    (w : List Bool) (i : Palette n) :
    ∃ f : Stream → Stream, Causal f ∧ ∀ b, let y := head i b (f b)
      p i y ≤ 0 ∧ (p i y = 0 → L.request P a w i y) := by
  by_cases h : marked w ∧ i = 0
  · obtain ⟨hw,rfl⟩ := h
    simp only [request,hw,and_self,ite_true]
    exact piece_of_inside P p hd a hg K win (L.sites w.length) (L.prefix_free _) _
      (L.finite_depth _)
  · obtain ⟨τ,hτ⟩ := win true i
    refine ⟨againstFirst τ,causal_second τ,fun b => ?_⟩
    have hb := hτ b
    simp [Goal,score,inward,nearDist,request,h] at hb ⊢
    omega

end Paper7.TreeGame.Garden.Plan
