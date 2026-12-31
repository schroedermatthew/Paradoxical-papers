import Paper7.AutoPorts

/-!
# Paper 7, §9.1. First return to a vertex position

Starting at a vertex, move to the next port and cross the corresponding edge.
An arrival from below can ascend only at a color increase. An arrival from
above can descend only at a color decrease in the parent direction. The two
depth estimates in the paper give a decreasing integer budget bounded by four.
-/

noncomputable section
namespace Paper7.Auto.Tree
open Port Pairing

variable {I X : Type} [Fintype I] [LinearOrder I] (T : Tree I X)

/-- Remaining edge budget, excluding the final turn onto the vertex. -/
def budget (z : State I X) : ℕ :=
  match z.2 with
  | here => 4
  | up => 2 - T.c (T.f z.1)
  | child _ => 3 - T.c z.1

theorem budget_upward (x : X) (u : Port I) (h : T.spin x u = up) :
    3 - T.c (T.f x) < T.budget (x,u) := by
  cases u with
  | up => exact (turn_up_ne _ _ _ h).elim
  | here => simp only [budget]; omega
  | child i =>
    have hlt : T.c x < T.c (T.f x) := by
      by_contra h'
      have hh : T.spin x here = up := turn_here _ (not_lt.mp h')
      cases (T.spin x).injective (h.trans hh.symm)
    have := T.hc (T.f x)
    simp only [budget]
    omega

theorem budget_downward (x : X) (u : Port I) (i : I) (h : T.spin x u = child i) :
    2 - T.c x < T.budget (x,u) := by
  cases u with
  | up =>
    have hgt : T.c (T.f x) < T.c x := by
      rcases lt_or_ge (T.c x) (T.c (T.f x)) with hh | hh
      · have hu : T.spin x up = here := turn_up _ hh
        cases h.symm.trans hu
      · exact lt_of_le_of_ne hh (T.ne x).symm
    have := T.hc x
    simp only [budget]
    omega
  | here => simp only [budget]; omega
  | child _ =>
    have := T.hc x
    simp only [budget]
    omega

theorem budget_decreases {z : State I X} (hz : T.good z) (hn : (T.step z).2 ≠ here) :
    T.budget (T.step z) < T.budget z := by
  obtain ⟨x,u⟩ := z
  have h := T.spin_good x hz
  change T.spin x u ∈ wheel (T.slots x) at h
  unfold step at *
  cases he : T.spin x u with
  | up => exact T.budget_upward x u he
  | here => exact (hn (by simp [he, jump])).elim
  | child i =>
    rw [he, child_mem] at h
    change 2 - T.c (T.f ((T.g i).symm x)) < _
    rw [show T.f ((T.g i).symm x) = x from parent_of_input h]
    exact T.budget_downward x u i he

/-- A nonempty traversal segment with no intermediate vertex position. -/
inductive Segment (U : Tree I X) : State I X → State I X → Prop where
  | one (z : State I X) : Segment U z (U.step z)
  | more {z y : State I X} : (U.step z).2 ≠ here → Segment U (U.step z) y → Segment U z y

variable {T} {z y : State I X}

theorem Segment.unique {v : State I X} (h : T.Segment z y) (hy : y.2 = here)
    (h' : T.Segment z v) (hv : v.2 = here) : y = v := by
  induction h generalizing v with
  | one => cases h' with
    | one => rfl
    | more hn _ => exact (hn hy).elim
  | more hn _ ih => cases h' with
    | one => exact (hn hv).elim
    | more _ h' => exact ih hy h' hv

theorem Segment.snoc (h : T.Segment z y) (hy : y.2 ≠ here) : T.Segment z (T.step y) := by
  induction h with
  | one => exact .more hy (.one _)
  | more hn _ ih => exact .more hn (ih hy)

theorem Segment.reverse (h : T.Segment z y) (hz : T.good z) :
    T.rev.Segment (T.jump y) (T.jump z) := by
  induction h with
  | one z =>
    have hh := Segment.one (U := T.rev) (T.jump (T.step z))
    rwa [T.step_reverse hz] at hh
  | @more z y hn _ ih =>
    have h' : (T.jump (T.step z)).2 ≠ here := by
      generalize T.step z = u at *
      obtain ⟨x,(_|_|i)⟩ := u <;> simp_all [jump]
    have hh := (ih (T.step_good hz)).snoc h'
    rwa [T.step_reverse hz] at hh

theorem Segment.positive (h : T.Segment z y) :
    ∃ n : ℕ, 0 < n ∧ T.step^[n] z = y := by
  induction h with
  | one => exact ⟨1, by decide, rfl⟩
  | more _ _ ih =>
    obtain ⟨n,_,he⟩ := ih
    exact ⟨n+1, Nat.succ_pos n, by rw [Function.iterate_succ_apply, he]⟩

variable (T)

/-- Up to n edge moves followed by a final turn onto the next vertex. -/
def seek : ℕ → State I X → State I X
  | 0, z => T.step z
  | n+1, z => if (T.step z).2 = here then T.step z else seek n (T.step z)

theorem seek_segment (n : ℕ) (z : State I X) : T.Segment z (T.seek n z) := by
  induction n generalizing z with
  | zero => exact .one _
  | succ n ih =>
    rw [seek]
    split
    · exact .one _
    · exact .more (by assumption) (ih _)

theorem seek_here (n : ℕ) (z : State I X) (hz : T.good z) (hb : T.budget z ≤ n) :
    (T.seek n z).2 = here := by
  induction n generalizing z with
  | zero =>
    rw [seek]
    by_contra hn
    have := T.budget_decreases hz hn
    omega
  | succ n ih =>
    rw [seek]
    split
    · assumption
    · rename_i hn
      exact ih _ (T.step_good hz) (Nat.le_of_lt_succ (lt_of_lt_of_le (T.budget_decreases hz hn) hb))

def next (x : X) : X := (T.seek 4 (x,here)).1

theorem next_segment (x : X) : T.Segment (x,here) (T.next x,here) := by
  have he : (T.seek 4 (x,here)).2 = here := T.seek_here _ _ (here_mem _) le_rfl
  rw [show (T.next x,here) = T.seek 4 (x,here) from Prod.ext rfl he.symm]
  exact T.seek_segment _ _

theorem next_inverse (x : X) : T.rev.next (T.next x) = x := by
  have h : T.rev.Segment (T.next x,here) (x,here) := (T.next_segment x).reverse (here_mem _)
  exact congrArg Prod.fst ((T.rev.next_segment (T.next x)).unique rfl h rfl)

def automorphism : X ≃ X where
  toFun := T.next
  invFun := T.rev.next
  left_inv := T.next_inverse
  right_inv := by
    have h := T.rev.next_inverse
    rw [T.rev_rev] at h
    exact h

end Paper7.Auto.Tree

