import Paper7.Proposition6

/-! # Paper 7, §15.5. Unmarked meetings and the score examples

Before averaging by depth, four layers already force one mark.
The final example at depth three instead uses the two-fifths estimate.
-/

namespace Paper7.Scores

/-- At an unmarked meeting of two positive inputs the smaller score increases. -/
theorem Meeting.strict {a b s : Load} (h : Meeting a b s false)
    (ha : 0 < a.flow) (hb : 0 < b.flow) : min a.score b.score < s.score := by
  have htwo := h.promote ha hb
  by_cases low : min a.score b.score < 2
  · exact low.trans_le htwo
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_of_not_gt low)
  have eq := inequality10 h h₁ h₂
  have cap₁ := score_bound a
  have cap₂ := score_bound b
  have cap₃ := score_bound s
  simp only [Bool.toNat_false,weight] at eq
  split_ifs at eq <;> omega

namespace Tree
variable {V τ : Type*} (T : Tree V τ)

private theorem increase {h : ℕ} {x : V} (hf : T.Full h x)
    (no : ∀ j < h, ∀ y, T.Below j x y → T.mark y = false) :
    h + 1 ≤ (T.load x).score := by
  induction h generalizing x with
  | zero =>
    change 0 < (T.load x).flow at hf
    unfold Load.score
    split_ifs <;> omega
  | succ h ih =>
    obtain ⟨l,r,a,b⟩ := hf
    have hl := ih a (fun j hj y hy => no (j+1) (by omega) y (.inl hy))
    have hr := ih b (fun j hj y hy => no (j+1) (by omega) y (.inr hy))
    have pos (v : Load) (e : h + 1 ≤ v.score) : 0 < v.flow := by
      unfold Load.score Load.flow at *
      split_ifs at e <;> omega
    have pl := pos _ hl
    have pr := pos _ hr
    have m := T.meeting x l r pl pr
    rw [no 0 (by omega) x rfl] at m
    exact Nat.succ_le_of_lt ((le_min hl hr).trans_lt (m.strict pl pr))

/-- A selected tree with positive bottom outputs has a mark strictly above
the bottom in the first four generations. -/
theorem four_generations {x : V} (hf : T.Full 4 x) :
    ∃ j < 4, ∃ y, T.Below j x y ∧ T.mark y = true := by
  by_contra! no
  have high := T.increase hf (fun j hj y hy => Bool.eq_false_iff.mpr (no j hj y hy))
  exact Nat.not_succ_le_self 4 (high.trans (score_bound _))

end Tree

/-- The two increases and the drop by three in the printed examples,
with the equation multiplied by two. -/
theorem weight_examples :
    weight 2 = 0 ∧ weight 3 = 2 ∧ weight 4 = 6 ∧
    2 * weight 3 = 4 + weight 2 + weight 2 ∧
    2 * weight 4 = 4 + weight 3 + weight 4 ∧
    2 * (weight 2 + 3) = weight 2 + weight 4 ∧
    2 * (weight 2 + 5) = 4 + weight 2 + weight 4 := by decide

/-- Figure 7 has two positive outputs, including the selected score two.
The output on the excursion has one traversal in each direction. -/
theorem figure7_scores :
    (Load.mk 1 0 0).score = 4 ∧ (Load.mk 0 1 0).score = 2 ∧
    (Load.mk 0 0 1).score = 1 ∧ (Load.mk 0 0 0).score = 0 ∧
    max (Load.mk 0 1 0).score (Load.mk 0 0 1).score = 2 ∧
    (1 : ℤ) - 1 = 0 := by decide

end Paper7.Scores

open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.Fine.Choice

/-- At depth three at least four different marked rooted types occur. -/
theorem depth_three {f : X 2 → X 2} (s : Choice 2 3 f) (h : Within 2 3 f)
    (hs : s.Normal) :
    ∃ (x : X 2) (a : Γ 2) (A : Finset (X 2)), 4 ≤ A.card ∧
      ∀ y ∈ A, BinaryBelow 3 (a • x) y ∧ s.ExcursionMark h.2.1 y := by
  obtain ⟨x,hx⟩ := s.proposition6 h hs
  exact ⟨x,hx 3⟩

end Paper7.TreeGame.Fine.Choice
