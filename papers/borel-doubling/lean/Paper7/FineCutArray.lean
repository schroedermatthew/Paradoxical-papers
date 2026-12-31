import Paper7.FineCutArrayNet

/-! # Paper 7 §§11.2 and 13.1. Cutoff estimates for array edge games

The geometric input only concerns a single prescribed star. At every
unused color the assignment on one half is reflected onto the other.
In particular no estimate on the flow is a hypothesis of the game.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Function Classical
open Paper7.Arrays.Example (Γ T)
namespace Paper7.TreeGame.Fine.Array

structure Presentation (n : ℕ) where
  atHead : Palette n → Play ℕ → Play ℕ → T n
  borel : ∀ i, Measurable (uncurry (atHead i))
  simple : ∀ i a b, changeAt i (atHead i a b) = -1
  join : ∀ I O : Finset (Palette n), I.card = n → O.card = n+1 → Disjoint I O →
    ∃ v : View (Palette n) ℕ, ∀ u, ∃ y : T n,
      (∀ i ∈ I, atHead i (branch u i) (center v u i) = y) ∧
      (∀ i ∈ O, atHead i (center v u i) (branch u i) = shift i y) ∧
      ∀ i, i ∉ I → i ∉ O → shift i y = y

namespace Presentation
variable {n r : ℕ} {f : T n → T n} (P : Presentation n) (s : Choice n r f)

def game (t : ℤ) : Score (Palette n) ℕ := fun i a b => net s t i (P.atHead i a b)

theorem tests (hi : Injective f) (t : ℤ) :
    Test (P.game s t) (P.game s (t-1)) (budget r t) := by
  intro I O hI hO hd
  obtain ⟨v,hv⟩ := P.join I O hI hO hd
  refine ⟨v,fun u => ?_⟩
  obtain ⟨y,hin,hout,hfix⟩ := hv u
  have e : ∑ i ∈ I ∪ O, net s t i y = ∑ i, net s t i y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rw [Finset.mem_union,not_or] at ha
    exact reflection s t i y (hfix i ha.1 ha.2)
  apply le_trans _ (inward s hi t y)
  rw [← e,Finset.sum_union hd,sub_eq_add_neg,← Finset.sum_neg_distrib]
  apply le_of_eq
  congr 1
  · exact Finset.sum_congr rfl fun i h => congrArg (net s t i) (hin i h)
  · apply Finset.sum_congr rfl
    intro i h
    have d := P.simple i (center v u i) (branch u i)
    rw [hout i h,flip] at d
    have e' := reverse_net s t i y
    rw [show changeAt i y = 1 by omega] at e'
    rw [game,hout i h,e',neg_neg]

theorem profile (hn : 2 ≤ n) (hi : Injective f) :
    ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower (P.game s t) c (b t c) ∧ Upper (P.game s t) c (b t c)) ∧
      FineCut r b :=
  fine_games hn (P.game s) (fun t c => (measurable_net s t c).comp (P.borel c))
    (fun t i => ⟨bound n r,fun _ _ => bounded s t i _⟩)
    (fun _ ht c _ _ => low s ht c _)
    (fun _ ht c => funext fun _ => funext fun _ => high s ht c _) (P.tests s hi)

theorem arrays (hn : 2 ≤ n) (mf : Measurable f) (hi : Injective f)
    (h : ∀ x, ∃ w : List (Palette n), w.length ≤ r ∧ (w.map generator).prod • x = f x) :
    ∃ s : Choice n r f, ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower (P.game s t) c (b t c) ∧ Upper (P.game s t) c (b t c)) ∧
      FineCut r b := by
  let _ := Arrays.Example.countable n
  obtain ⟨s⟩ := choose_words (fun g => (continuous_const_smul g).measurable) f mf h
  exact ⟨s,P.profile s hn hi⟩

end Presentation
end Paper7.TreeGame.Fine.Array
