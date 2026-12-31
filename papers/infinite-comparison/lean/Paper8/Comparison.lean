import Paper8.Translates
import Paper8.Tower
import Paper8.Labels
import Paper8.TowerExpansion

/-! §§3 and 9. Theorem C, including the implication from multiplicity
one to comparison when the quotient admits paradoxical towers. -/

namespace Paper8

variable {G Q X : Type} [Group G] [Group Q] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (π : G →* Q) (hsurj : Function.Surjective π)
    (hmin : MulAction.IsMinimal G X)

include hsurj hmin

theorem comparison_of_single [Infinite X] (h : ∀ V : Set X, IsOpen V → V.Nonempty → mπ π V = 1)
    (ha : TopologicallyAmenable G X) {p : ℕ} (hp : 0 < p) (ht : Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  have hm := (minimal_iff_hits G X).mp hmin
  obtain ⟨O,v,ho,hn,hi,hd⟩ := disjoint_translates hm p hv hne
  obtain ⟨F,hc,hj⟩ := (mπ_one_iff π hm ho hn).mp (h O ho hn)
  exact tower_comparison π hsurj hp ht ha ho v hi hd F hc hj

/-- Theorem C. The group hypothesis is the negation of the left Følner
criterion used in the text. The second conclusion has all its uniform
quantifiers, even when the centers of the targets vary. -/
theorem theoremC [Nonempty X] (hna : ¬ LeftFolner Q) :
    let one := ∀ V : Set X, IsOpen V → V.Nonempty → mπ π V = 1
    let divergence := ∀ r : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ V : Set X, IsOpen V → V.Nonempty →
      Metric.diam V < η → r < mπ π V
    (one ∨ divergence) ∧ (divergence ↔ ¬ one) ∧
    (one → Infinite X → TopologicallyAmenable G X → (∃ p, 0 < p ∧ Towers Q p) →
      ∀ V : Set X, IsOpen V → V.Nonempty → Compares G V) := by
  have hm := (minimal_iff_hits G X).mp hmin
  refine ⟨theoremC_dichotomy π hsurj hna hm, theoremC_exclusive π hsurj hna hm, ?_⟩
  rintro hone hX ha ⟨p,hp,t⟩ V hv hn
  exact comparison_of_single π hsurj hmin hone ha hp t hv hn

end Paper8
