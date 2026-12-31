import Mathlib.Data.Set.Finite.List
import Paper3.RWordDist

/-!
# Paper 11: reduced words as vertices of a tree (Section 6)

The vertices of a rooted tree with colored edges are the reduced words of colors. `w.neighbor c` is the other end of the edge with the color `c` at `w`,
`w.parent` is the neighbor on the way to the root, and `w.step c` is the name of `w` after the root was moved along the edge with the color `c`.
-/

namespace Paper11

open Paper3

namespace Wd

variable {Col : Type*}

/-- The color of the edge from `w` to its parent. -/
def last (w : RWord Col) : Option Col := w.1.getLast?

theorem last_nil : last (RWord.nil : RWord Col) = none := rfl

theorem last_eq_none {w : RWord Col} : last w = none ↔ w = RWord.nil := by
  rw [last, List.getLast?_eq_none_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Induction from the root outward. -/
theorem induct {P : RWord Col → Prop} (h0 : P RWord.nil) (h1 : ∀ w c, last w = some c → P w.parent → P w) : ∀ w, P w := by
  have h2 : ∀ n (w : RWord Col), w.1.length = n → P w := by
    intro n
    induction n with
    | zero => intro w hw; rw [show w = RWord.nil from Subtype.ext (List.eq_nil_of_length_eq_zero hw)]; exact h0
    | succ n ih =>
      intro w hw
      rcases h : last w with _ | c
      · rw [last_eq_none.1 h]; exact h0
      · exact h1 w c h (ih _ (by rw [RWord.parent_length, hw]; rfl))
  exact fun w => h2 _ w rfl

theorem length_parent_lt {w : RWord Col} {c : Col} (h : last w = some c) : w.parent.1.length < w.1.length := by
  rw [RWord.parent_length]
  have h1 : w.1 ≠ [] := fun h2 => by rw [last, h2] at h; exact absurd h (by simp)
  have h2 := List.length_pos_iff.2 h1
  omega

variable [DecidableEq Col]

/-- The edge from `w` to its parent has the color `last w`. -/
theorem neighbor_last {w : RWord Col} {c : Col} (h : last w = some c) : w.neighbor c = w.parent := by
  obtain ⟨l, hl⟩ : ∃ l, w.1 = l ++ [c] := List.getLast?_eq_some_iff.1 h
  refine Subtype.ext ?_
  change RWord.neighborList w.1 c = w.1.dropLast
  rw [hl, RWord.neighborList, List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropLast_concat]
  simp [RWord.stepList]

theorem parent_neighbor {w : RWord Col} {c : Col} (h : last w = some c) : w.parent.neighbor c = w := by
  rw [← neighbor_last h, RWord.neighbor_invol]

/-- One of the two ends of an edge is the parent of the other. -/
theorem edge_cases (w : RWord Col) (c : Col) : last w = some c ∨ (last (w.neighbor c) = some c ∧ (w.neighbor c).parent = w) := by
  by_cases h : last w = some c
  · exact Or.inl h
  · right
    have h1 : (w.neighbor c).1 = w.1 ++ [c] := by
      change RWord.neighborList w.1 c = _
      rcases h2 : w.1.reverse with _ | ⟨a, l⟩
      · have h3 : w.1 = [] := List.reverse_eq_nil_iff.1 h2
        simp [RWord.neighborList, h3, RWord.stepList]
      · have h3 : w.1 = l.reverse ++ [a] := by rw [← List.reverse_reverse w.1, h2, List.reverse_cons]
        have h4 : c ≠ a := by
          rintro rfl
          exact h (List.getLast?_eq_some_iff.2 ⟨_, h3⟩)
        simp [RWord.neighborList, h3, RWord.stepList, h4]
    refine ⟨List.getLast?_eq_some_iff.2 ⟨_, h1⟩, Subtype.ext ?_⟩
    change (w.neighbor c).1.dropLast = w.1
    rw [h1, List.dropLast_concat]

theorem last_single (c : Col) : last (RWord.single c) = some c := rfl

theorem parent_single (c : Col) : (RWord.single c).parent = RWord.nil := rfl

theorem single_ne_nil (c : Col) : RWord.single c ≠ RWord.nil := fun h => absurd (congrArg Subtype.val h) (by simp [RWord.single, RWord.nil])

theorem step_eq_nil {c : Col} {w : RWord Col} : w.step c = RWord.nil ↔ w = RWord.single c := by
  constructor
  · intro h
    rw [← RWord.step_invol c w, h, RWord.step_nil]
  · rintro rfl
    exact RWord.step_single_self c

/-- Moving the root along the edge with the color `c` changes no other edge. -/
theorem last_step {c : Col} {w : RWord Col} (h0 : w ≠ RWord.nil) (h1 : w ≠ RWord.single c) :
    last (w.step c) = last w ∧ (w.step c).parent = w.parent.step c := by
  obtain ⟨a, ha⟩ : ∃ a, last w = some a := Option.ne_none_iff_exists'.1 fun h => h0 (last_eq_none.1 h)
  have h2 : last (w.step c) = some a := by
    obtain ⟨l, hl⟩ : ∃ l, w.1 = l ++ [a] := List.getLast?_eq_some_iff.1 ha
    refine List.getLast?_eq_some_iff.2 ?_
    change ∃ ys, RWord.stepList c w.1 = ys ++ [a]
    rw [hl]
    rcases l with _ | ⟨b, l⟩
    · have h3 : c ≠ a := by
        rintro rfl
        exact h1 (Subtype.ext hl)
      exact ⟨[c], by simp [RWord.stepList, h3]⟩
    · by_cases h3 : c = b
      · exact ⟨l, by simp [RWord.stepList, h3]⟩
      · exact ⟨c :: b :: l, by simp [RWord.stepList, h3]⟩
  refine ⟨h2.trans ha.symm, ?_⟩
  rw [← neighbor_last h2, ← neighbor_last ha, RWord.step_neighbor_comm]

/-- A set of vertices that contains the parents of its members. -/
def Closed (S : Finset (RWord Col)) : Prop := RWord.nil ∈ S ∧ ∀ w ∈ S, w.parent ∈ S

variable [Finite Col]

theorem finite_ball (n : ℕ) : {w : RWord Col | w.1.length ≤ n}.Finite :=
  Set.Finite.preimage Subtype.val_injective.injOn (List.finite_length_le Col n)

/-- The ball of radius `n` around the root. -/
noncomputable def ball (n : ℕ) : Finset (RWord Col) := (finite_ball n).toFinset

theorem mem_ball {n : ℕ} {w : RWord Col} : w ∈ ball n ↔ w.1.length ≤ n := by rw [ball, Set.Finite.mem_toFinset]; rfl

theorem closed_ball (n : ℕ) : Closed (ball (Col := Col) n) :=
  ⟨mem_ball.2 (Nat.zero_le _), fun w hw => mem_ball.2 (by rw [RWord.parent_length]; exact (Nat.sub_le _ _).trans (mem_ball.1 hw))⟩

theorem finite_twoBalls (n : ℕ) (c : Col) : {w : RWord Col | w.1.length ≤ n ∨ (w.step c).1.length ≤ n}.Finite :=
  (finite_ball n).union ((finite_ball n).preimage (RWord.step_injective c).injOn)

/-- The balls of radius `n` around the two ends of the edge with the color `c` at the root. -/
noncomputable def twoBalls (n : ℕ) (c : Col) : Finset (RWord Col) := (finite_twoBalls n c).toFinset

theorem mem_twoBalls {n : ℕ} {c : Col} {w : RWord Col} : w ∈ twoBalls n c ↔ w.1.length ≤ n ∨ (w.step c).1.length ≤ n := by
  rw [twoBalls, Set.Finite.mem_toFinset]; rfl

theorem step_mem_twoBalls {n : ℕ} {c : Col} {w : RWord Col} : w.step c ∈ twoBalls n c ↔ w ∈ twoBalls n c := by
  rw [mem_twoBalls, mem_twoBalls, RWord.step_invol, or_comm]

theorem closed_twoBalls (n : ℕ) (c : Col) : Closed (twoBalls n c) := by
  refine ⟨mem_twoBalls.2 (Or.inl (Nat.zero_le _)), fun w hw => ?_⟩
  by_cases h0 : w = RWord.nil
  · rw [h0]; exact mem_twoBalls.2 (Or.inl (Nat.zero_le _))
  by_cases h1 : w = RWord.single c
  · rw [h1]; exact mem_twoBalls.2 (Or.inl (Nat.zero_le _))
  rcases mem_twoBalls.1 hw with h2 | h2
  · exact mem_twoBalls.2 (Or.inl (by rw [RWord.parent_length]; omega))
  · exact mem_twoBalls.2 (Or.inr (by rw [← (last_step h0 h1).2, RWord.parent_length]; omega))

/-- Every finite set of words lies in a ball. -/
theorem subset_ball (I : Finset (RWord Col)) : ∃ n, I ⊆ ball n :=
  ⟨I.sup fun w => w.1.length, fun _ hw => mem_ball.2 (Finset.le_sup (f := fun w : RWord Col => w.1.length) hw)⟩

theorem ball_subset_twoBalls (n : ℕ) (c : Col) : ball n ⊆ twoBalls n c := fun _ hw => mem_twoBalls.2 (Or.inl (mem_ball.1 hw))

end Wd

end Paper11
