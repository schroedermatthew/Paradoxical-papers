import Paper7.FineCut

/-! # Paper 7 §13.1. The common route radius controls the sign windows

The sum of all word lengths is useful as a uniform bound on the absolute
score. Here only the longest individual word controls the positions of
the cutoff windows. In particular an injection using many words of
length at most r has the same windows as one using a single such word.
-/

open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame

namespace Paper7.TreeGame.Routes
variable {n r : ℕ} {A : Type} [Fintype A] (P : Routes n A)

/-- The refined central budget with an arbitrary common length bound. -/
theorem fine_balance (len : ∀ a, (P.word a).length ≤ r)
    (ha : ∀ x, P.arrivals x ≤ 1) (hd : ∀ x, P.departures x = 1)
    (t : ℤ) (x : X n) : balance P.net t x ≤ budget r t := by
  rw [P.equation]
  have nonneg : 0 ≤ P.retained t x := Finset.sum_nonneg fun a _ => by
    unfold starts
    split
    · exact (P.bit _ _).1
    · exact le_rfl
  have := ha x
  by_cases ht : (r:ℤ) ≤ t
  · have all : P.retained t x = 1 := by
      rw [← hd x]
      apply Finset.sum_congr rfl
      intro a _
      exact starts_all (by have := len a; omega) _ _
    unfold budget
    split_ifs <;> omega
  unfold budget
  split_ifs <;> omega

variable [NeZero n]

theorem fine_cutoffs (hn : 2 ≤ n) (len : ∀ a, (P.word a).length ≤ r)
    (ha : ∀ x, P.arrivals x ≤ 1) (hd : ∀ x, P.departures x = 1) :
    ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower (P.game t) c (b t c) ∧ Upper (P.game t) c (b t c)) ∧
      FineCut r b := by
  apply fine_games hn P.game P.measurable_game
    (fun t c => ⟨P.R,fun _ _ => P.bounded _ _ _⟩)
  · intro t ht c x y
    unfold game net
    apply Finset.sum_eq_zero
    intro a _
    rw [flow_low _ _ t (by have := len a; omega)]
    rfl
  · intro t ht c
    funext x y
    unfold game net
    apply Finset.sum_congr rfl
    intro a _
    have le := len a
    rw [flow_high (P.word a) _ t r (by omega) (by omega)]
  · exact fun t => P.test t _ (P.fine_balance len ha hd t)

end Paper7.TreeGame.Routes
