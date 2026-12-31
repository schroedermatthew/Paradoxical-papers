import Paper7.CutoffColors

/-! # Paper 7 §13.1. Cutoff windows and exceptional colors

The adjacent-height estimates are turned into statements at a single
height. The lower estimate at t comes from the budget at t + 1, hence
the shift by one in the interval for the negative exceptional color.
-/

open Paper7.Threshold Paper2.EdgeGame

namespace Paper7.Barrier

variable {n r : ℕ}

/-- The entire pattern of game values in §13.1. -/
structure FineCut (r : ℕ) (b : ℤ → Palette n → ℤ) : Prop where
  medians : ∀ t, median (b t) = 0
  values : ∀ t i, b t i = -1 ∨ b t i = 0 ∨ b t i = 1
  positive : ∀ t, (Finset.univ.filter fun i => b t i = 1).card ≤ 1
  negative : ∀ t, (Finset.univ.filter fun i => b t i = -1).card ≤ 1
  adjacent : ∀ t i j, b t i = 1 → b (t-1) j = -1 → i = j
  positive_range : ∀ t i, 0 < b t i → 0 ≤ t ∧ t < r
  negative_range : ∀ t i, b t i < 0 → -1 ≤ t ∧ t < (r:ℤ)-1

theorem fine_of_signs {b : ℤ → Palette n → ℤ}
    (med : ∀ t, median (b t) = 0)
    (signs : ∀ t, Signs (b t) (b (t-1)) (budget r t)) : FineCut r b := by
  have lo (t : ℤ) : Signs (b (t+1)) (b t) (budget r (t+1)) := by
    simpa only [add_sub_cancel_right] using signs (t+1)
  have lim (t) : budget r t ≤ 1 := by unfold budget; split <;> omega
  refine ⟨med,?_,?_,?_,?_,?_,?_⟩
  · intro t i
    have := (signs t).upper i
    have := (lo t).lower i
    have := lim t
    have := lim (t+1)
    omega
  · intro t
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (signs t).positive i j (by rw [(Finset.mem_filter.mp hi).2]; decide)
      (by rw [(Finset.mem_filter.mp hj).2]; decide)
  · intro t
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (lo t).negative i j (by rw [(Finset.mem_filter.mp hi).2]; decide)
      (by rw [(Finset.mem_filter.mp hj).2]; decide)
  · intro t i j a c
    exact (signs t).adjacent i j (by omega) (by omega)
  · intro t i hi
    have h := (signs t).upper i
    unfold budget at h
    split at h <;> omega
  · intro t i hi
    have h := (lo t).lower i
    unfold budget at h
    split at h <;> omega

namespace FineCut

variable {b : ℤ → Palette n → ℤ} (h : FineCut r b)
include h

theorem vanishes (t : ℤ) (ht : t < -1 ∨ (r:ℤ) ≤ t) (i) : b t i = 0 := by
  have := h.positive_range t i
  have := h.negative_range t i
  omega

/-- Except for at most two colors the value is zero. -/
theorem nonzero (t : ℤ) : (Finset.univ.filter fun i => b t i ≠ 0).card ≤ 2 := by
  let A := Finset.univ.filter fun i => b t i = -1
  let B := Finset.univ.filter fun i => b t i = 1
  have sub : (Finset.univ.filter fun i => b t i ≠ 0) ⊆ A ∪ B := by
    intro i hi
    have ne := (Finset.mem_filter.mp hi).2
    simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have := h.values t i
    omega
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (h.negative t) (h.positive t)))

end FineCut

/-- The numerical conclusion only needs the star test with the exact
budget, vanishing far below the support, and constant payoffs above it.
Both the array and rooted versions have this same game-theoretic step. -/
theorem fine_games (hn : 2 ≤ n) (p : ℤ → Score (Palette n) ℕ)
    (meas : ∀ t c, Measurable (Function.uncurry (p t c)))
    (bound : ∀ t c, ∃ B : ℤ, ∀ x y, -B ≤ p t c x y ∧ p t c x y ≤ B)
    (low : ∀ t < -(r:ℤ), ∀ c x y, p t c x y = 0)
    (high : ∀ t ≥ (r:ℤ), ∀ c, p t c = p r c)
    (tests : ∀ t, Test (p t) (p (t-1)) (budget r t)) :
    ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower (p t) c (b t c) ∧ Upper (p t) c (b t c)) ∧ FineCut r b := by
  let B : CutGames n r 0 := {
    p := p
    meas := meas
    bound := bound
    low := low
    high := high _ (by omega)
    stars := fun t => ⟨budget r t,by unfold budget; split <;> omega,tests t⟩
    terminal := by
      have h := tests ((r:ℤ)+1)
      rw [add_sub_cancel_right,budget,ite_eq_right (by omega)] at h
      exact h }
  choose b hb using fun t c => Games.integerValue (p t) (meas t) c (bound t c)
  have zero (t) (ht : t < -(r:ℤ)) (i) : b t i = 0 := by
    obtain ⟨x,y,h⟩ := attained (hb t i).1 (hb t i).2
    exact h.symm.trans (low t ht i x y)
  have terminal (t) (ht : (r:ℤ) ≤ t) (i) : b t i = 0 :=
    Games.sameValue (high t ht i) (hb _ _) (B.neutral (by omega) i)
  have bal (t) := (tests t).transfer (f := b t) (g := b (t-1))
    (fun i => (hb _ i).1) (fun i => (hb _ i).2)
  obtain ⟨med,signs⟩ := balanced_cutoffs hn b zero terminal bal
  exact ⟨b,⟨hb,fine_of_signs med signs⟩,fun a ha =>
    funext fun t => funext fun i => Games.sameValue rfl (ha.1 t i) (hb t i)⟩

end Paper7.Barrier
