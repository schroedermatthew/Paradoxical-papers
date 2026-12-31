import Paper7.ShortCountsBase
import Paper7.FineCutMoves

/-! # Paper 7, §15. Padding Borel choices of words of length at most three

Products act from the right. The three entries below are in travel
order. An identity in the middle round covers all words of length at
most two, so the same representation works at both radii.
-/

noncomputable section
open Function Set Classical Paper7.Threshold

namespace Paper7.TreeGame.Short

variable {n r : ℕ} {f : X n → X n}

abbrev Triple (n : ℕ) := Option (Palette n) × Option (Palette n) × Option (Palette n)

def pad : List (Palette n) → Triple n
  | [] => (none,none,none)
  | [a] => (some a,none,none)
  | [a,b] => (some b,none,some a)
  | a :: b :: c :: _ => (some c,some b,some a)

def finish (t : Triple n) (x : X n) : X n := go t.2.2 (go t.2.1 (go t.1 x))
def start (t : Triple n) (x : X n) : X n := go t.1 (go t.2.1 (go t.2.2 x))

theorem finish_start (t : Triple n) (x : X n) : finish t (start t x) = x := by
  rw [finish,start,go_twice,go_twice,go_twice]

theorem start_finish (t : Triple n) (x : X n) : start t (finish t x) = x := by
  rw [start,finish,go_twice,go_twice,go_twice]

theorem pad_finish (w : List (Palette n)) (hw : w.length ≤ 3) (x : X n) :
    finish (pad w) x = (w.map generator).prod • x := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  all_goals simp [pad,finish,go,mul_smul] at *
  omega

theorem pad_mid (w : List (Palette n)) (hw : w.length ≤ 2) : (pad w).2.1 = none := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
  all_goals simp [pad] at *

open scoped Paper7.TreeGame.Fine

/-- At a terminal vertex, each possible word has a unique possible
starting point. Injectivity makes the selected word unique as well. -/
theorem terminal (s : Fine.Choice n r f) (hr : r ≤ 3) (hi : Injective f) (x : X n) :
    (∑ a : Fine.Word n r, s.routes.src a (start (pad a.val) x)) =
      if x ∈ range f then (1 : ℤ) else 0 := by
  have move (y) : finish (pad (s.w y).val) y = f y :=
    (pad_finish _ ((s.w y).property.trans hr) y).trans (s.move y)
  have hit (a : Fine.Word n r) (ha : s.w (start (pad a.val) x) = a) :
      f (start (pad a.val) x) = x := by
    rw [← move,ha,finish_start]
  split
  · rename_i hx
    obtain ⟨y,hy⟩ := hx
    rw [Finset.sum_eq_single_of_mem (s.w y) (Finset.mem_univ _) ?_]
    · rw [← hy,← move,start_finish]
      simp [Fine.Choice.routes]
    · intro a _ ha
      have ne : s.w (start (pad a.val) x) ≠ a := by
        intro e
        apply ha
        exact e.symm.trans (congrArg s.w (hi ((hit a e).trans hy.symm)))
      exact ite_eq_right ne
  · rename_i hx
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun e => hx ⟨_,hit a e⟩)

end Paper7.TreeGame.Short
