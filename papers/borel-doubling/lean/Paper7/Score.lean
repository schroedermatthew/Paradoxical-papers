import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paper 7, §§15.3 and 15.5. Excursions and weights

The exchange inequalities constrain the positions of opposed crossings. The local
counting argument for Proposition 6 starts with traversal counts on the two
inputs and three outputs. Its hypotheses record the path-routing facts used
after exchanges, including how many positive outputs remain available.
-/

namespace Paper7.Scores

/-- The exchange inequality in §15.3 precludes opposed traversals at bound two. -/
theorem no_opposition_two {a b c d : ℕ}
    (h₁ : a + 1 + b ≤ 2) (h₂ : c + 1 + d ≤ 2) : max (a + d) (b + c) ≤ 2 := by
  omega

/-- At bound three, opposed traversals must be a first and a last step of
two paths of full length, in one of the two orders. -/
theorem opposition_three {a b c d : ℕ} (h₁ : a + 1 + b ≤ 3) (h₂ : c + 1 + d ≤ 3)
    (hop : 3 < max (a + d) (b + c)) :
    (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 0) := by
  omega

/-- Forward traversals of a positive edge with 0, 1 and 2 steps left, respectively.
An output without positive flow is represented by three zeros. -/
structure Load where
  last : ℕ
  middle : ℕ
  first : ℕ
  deriving DecidableEq

def Load.flow (a : Load) := a.last + a.middle + a.first

/-- §15.5. Zero is reserved for an edge without positive flow. -/
def Load.score (a : Load) :=
  if 0 < a.last then 4 else if 2 ≤ a.middle then 3 else
  if 0 < a.middle then 2 else if 0 < a.flow then 1 else 0

def weight (j : ℕ) : ℕ := if j = 4 then 6 else if j = 3 then 2 else 0

theorem weight_bound (j : ℕ) : weight j ≤ 6 := by unfold weight; split_ifs <;> decide

theorem score_bound (a : Load) : a.score ≤ 4 := by unfold Load.score; split_ifs <;> decide

theorem score_two_iff (a : Load) : 2 ≤ a.score ↔ 0 < a.last + a.middle := by
  unfold Load.score
  split_ifs <;> omega

theorem weight_score (a : Load) : weight a.score =
    if 0 < a.last then 6 else if 2 ≤ a.middle then 2 else 0 := by
  unfold Load.score
  split_ifs <;> rfl

/-- §15.5. At two positive inputs at most one path ends. If the selected
positive output has no last step, let q count positive outputs. Each incoming
middle step uses a distinct zero-flow output. Returning traversals and incoming
first steps supply middle steps on positive outputs. Their total is bounded by
q times the maximum when this maximum is 0 or 1. A last and an excursion on
opposite inputs force a mark. -/
structure Meeting (a b s : Load) (mark : Bool) : Prop where
  end_unique : a.last + b.last ≤ 1
  excursions : s.last = 0 →
    ∃ q : ℕ, 1 ≤ q ∧ q + a.middle + b.middle ≤ 3 ∧
      (s.middle ≤ 1 → a.middle + b.middle + a.first + b.first ≤ q * s.middle) ∧
      ((0 < a.last ∧ 0 < b.middle ∨ 0 < b.last ∧ 0 < a.middle) → mark = true)

/-- §15.5. A positive last output gets priority. In the other case every
output with positive flow has at most as many middle steps as the selector
when the latter has fewer than two. -/
theorem middle_le_of_max {s t : Load} (h : t.score ≤ s.score)
    (hl : s.last = 0) (hm : s.middle ≤ 1) : t.last = 0 ∧ t.middle ≤ s.middle := by
  unfold Load.score at h
  split_ifs at h <;> omega

/-- §15.5. Realize the aggregate hypotheses of a meeting from counts on the
three individual outputs. The premises express distinct excursions,
the return of each excursion as a middle step and the definition of a mark. -/
theorem meeting_of_counts {a b : Load} {out : Fin 3 → Load} {i : Fin 3} {mark : Bool}
    (hend : a.last + b.last ≤ 1)
    (hmax : ∀ j, (out j).score ≤ (out i).score)
    (hpos : 0 < ∑ j, (out j).flow)
    (hslots : (∀ j, (out j).last = 0) →
      (Finset.univ.filter fun j => 0 < (out j).flow).card + a.middle + b.middle ≤ 3)
    (hreturn : (∀ j, (out j).last = 0) →
      a.middle + b.middle + a.first + b.first ≤ ∑ j, (out j).middle)
    (hmark : (∀ j, (out j).last = 0) →
      (0 < a.last ∧ 0 < b.middle ∨ 0 < b.last ∧ 0 < a.middle) → mark = true) :
    Meeting a b (out i) mark := by
  refine ⟨hend, fun hl => ?_⟩
  have hz : ∀ j, (out j).last = 0 := by
    intro j
    have h := hmax j
    unfold Load.score at h
    split_ifs at h <;> omega
  let P := Finset.univ.filter fun j => 0 < (out j).flow
  have hP : P.Nonempty := by
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hne⟩⟩
  refine ⟨P.card, Finset.card_pos.mpr hP, hslots hz, fun hm => ?_, hmark hz⟩
  calc
    _ ≤ ∑ j, (out j).middle := hreturn hz
    _ = ∑ j ∈ P, (out j).middle := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hj'
      have hn : ¬ 0 < (out j).flow := fun hp => hj' (Finset.mem_filter.mpr ⟨hj, hp⟩)
      unfold Load.flow at hn
      omega
    _ ≤ ∑ _j ∈ P, (out i).middle :=
      Finset.sum_le_sum fun j _ => (middle_le_of_max (hmax j) hl hm).2
    _ = _ := by simp

variable {a b s : Load} {mark : Bool}

/-- Both positive inputs force output score at least two. -/
theorem Meeting.promote (h : Meeting a b s mark)
    (ha : 0 < a.flow) (hb : 0 < b.flow) : 2 ≤ s.score := by
  rw [score_two_iff]
  by_contra! hz
  obtain ⟨q, _, _, bound, _⟩ := h.excursions (by omega)
  have he := h.end_unique
  have hm := bound (by omega)
  rw [show s.middle = 0 by omega, mul_zero] at hm
  unfold Load.flow at ha hb
  omega

/-- §15.5. With no positive last output, two excursions force two middle steps
on the sole positive output. -/
theorem Meeting.middle_bounds (h : Meeting a b s mark) (hl : s.last = 0) :
    a.middle + b.middle ≤ 2 ∧ (s.middle ≤ 1 → a.middle + b.middle ≤ 1) := by
  obtain ⟨q, hq, hslots, bound, _⟩ := h.excursions hl
  refine ⟨by omega, fun hm => ?_⟩
  have hq' := Nat.mul_le_mul_left q hm
  have := bound hm
  omega

/-- Equation (10) with both sides doubled. The integral form avoids any rounding. -/
theorem inequality10 (h : Meeting a b s mark) (ha : 2 ≤ a.score) (hb : 2 ≤ b.score) :
    4 + weight a.score + weight b.score ≤ 2 * (weight s.score + 5 * mark.toNat) := by
  rw [score_two_iff] at ha hb
  rw [weight_score, weight_score, weight_score]
  have he := h.end_unique
  by_cases hl : 0 < s.last
  · rw [ite_eq_left hl]
    split_ifs <;> omega
  rw [ite_eq_right hl]
  obtain ⟨h2, h1⟩ := h.middle_bounds (by omega)
  obtain ⟨_, _, _, _, hit⟩ := h.excursions (by omega)
  by_cases hm : 2 ≤ s.middle
  · rw [ite_eq_left hm]
    by_cases hmark : mark = true
    · rw [hmark, Bool.toNat_true]
      split_ifs <;> omega
    have hn := mt hit hmark
    split_ifs <;> omega
  · rw [ite_eq_right hm]
    have hsum := h1 (by omega)
    have hmark := hit (by omega)
    rw [hmark, Bool.toNat_true]
    split_ifs <;> omega

/-- §15.5. At the meeting in Figure 7 equality holds, so replacing five by
four in the weight correction fails. -/
theorem figure7 :
    Meeting ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ true ∧
    weight 2 + 5 = 2 + (weight 4 + weight 2) / 2 ∧
    weight 2 + 4 < 2 + (weight 4 + weight 2) / 2 := by
  refine ⟨⟨by decide, fun _ => ⟨2, by decide, by decide, fun _ => by decide, fun _ => rfl⟩⟩,
    by decide, by decide⟩

end Paper7.Scores
