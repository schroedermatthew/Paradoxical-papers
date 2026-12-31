import Paper7.Games
import Paper7.ThresholdTree

/-! # Paper 7, §§3.2–3.5. The edge-game obstruction -/

open Paper2.EdgeGame Paper7.Threshold

namespace Paper7.Games

/-- If every prescribed star can be assembled by a causal center view,
bounded Borel payoffs respecting (2) and (3) force at least n output tags.
This formulation separates the coding of the colored trees from the game. -/
theorem cutoff_games {n k R : ℕ} (p : ℤ → Score (Palette n) ℕ)
    (hM : ∀ t c, Measurable (Function.uncurry (p t c)))
    (hB : ∀ t c, ∃ B : ℤ, ∀ x y, -B ≤ p t c x y ∧ p t c x y ≤ B)
    (low : ∀ t < -(R : ℤ), ∀ c x y, p t c x y = 0)
    (high : ∀ c, p ((R : ℤ)+1) c = p R c)
    (bal : ∀ t : ℤ, ∀ I O : Finset (Palette n),
      I.card = n → O.card = n+1 → Disjoint I O →
      ∃ v : View (Palette n) ℕ, ∀ u,
        (∑ i ∈ I, p t i (branch u i) (center v u i)) -
        (∑ i ∈ O, p (t-1) i (center v u i) (branch u i)) ≤ cutoff k R t) :
    n ≤ k := by
  by_contra! hk
  choose b hb using fun t c => integerValue (p t) (hM t) c (hB t c)
  apply tree_obstruction (R := R) hk b
  · intro t ht c
    obtain ⟨σ, hs⟩ := (hb t c).1
    obtain ⟨τ, hu⟩ := (hb t c).2
    exact le_antisymm ((hs (fun _ => 0)).trans_eq (low t ht c _ _))
      ((low t ht c _ _).symm.trans_le (hu (fun _ => 0)))
  · exact fun c => sameValue (high c) (hb _ _) (hb _ _)
  · intro t I O hI hO hd
    obtain ⟨v,hv⟩ := bal t I O hI hO hd
    exact jointBound _ _ _ _ (fun c => (hb t c).1) (fun c => (hb (t-1) c).2) I O hd v _ hv

end Paper7.Games
