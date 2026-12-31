import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Equiv.List
import Paper3.RWord

/-!
# Paper 3, §3.2: Longest common prefix, shift-invariant tree distance, and finite balls on `RWord`

Defines `lcp`, shift-invariant tree distance `dist`, triangle inequality `dist_triangle`,
distance-marking palette size `paletteSize`, and finite radius balls `ballFinset`.
-/

noncomputable section
open Classical

namespace Paper3
section RWord
variable {Col : Type*} [DecidableEq Col]
namespace RWord

/-! ### Longest common prefix and shift-invariant tree distance on `RWord Col` -/

def lcp : List Col → List Col → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then 1 + lcp as bs else 0

theorem lcp_comm : ∀ u v : List Col, lcp u v = lcp v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [lcp]
    by_cases h : a = b
    · subst h; simp [lcp_comm as bs]
    · simp [h, Ne.symm h]

theorem lcp_self : ∀ u : List Col, lcp u u = u.length
  | [] => rfl
  | a :: as => by simp [lcp, lcp_self as]; omega

theorem lcp_le_left : ∀ u v : List Col, lcp u v ≤ u.length
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: as, b :: bs => by
    simp only [lcp, List.length_cons]
    split_ifs
    · have := lcp_le_left as bs; omega
    · omega

theorem lcp_le_right (u v : List Col) : lcp u v ≤ v.length := by
  rw [lcp_comm]; exact lcp_le_left v u

theorem lcp_eq_length_iff : ∀ u v : List Col, lcp u v = u.length ∧ lcp u v = v.length ↔ u = v
  | [], [] => by simp [lcp]
  | [], _ :: _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | a :: as, b :: bs => by
    simp only [lcp, List.length_cons]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte, List.cons.injEq, true_and]
      have ih := lcp_eq_length_iff as bs
      constructor
      · intro ⟨h1, h2⟩; exact ih.mp ⟨by omega, by omega⟩
      · intro heq; subst heq; have := ih.mpr rfl; omega
    · simp only [h, ↓reduceIte, List.cons.injEq, false_and, iff_false]
      rintro ⟨h1, _⟩; omega

/-- Tree distance between reduced words: `|u| + |v| - 2 * lcp(u, v)`. -/
def dist (u v : RWord Col) : ℕ := u.1.length + v.1.length - 2 * lcp u.1 v.1

theorem dist_self (u : RWord Col) : dist u u = 0 := by
  simp [dist, lcp_self]; omega

theorem dist_symm (u v : RWord Col) : dist u v = dist v u := by
  simp only [dist, lcp_comm u.1 v.1, add_comm]

theorem dist_eq_zero_iff (u v : RWord Col) : dist u v = 0 ↔ u = v := by
  have hl1 := lcp_le_left u.1 v.1
  have hl2 := lcp_le_right u.1 v.1
  constructor
  · intro h
    simp only [dist] at h
    exact Subtype.ext ((lcp_eq_length_iff u.1 v.1).mp ⟨by omega, by omega⟩)
  · intro h; subst h; exact dist_self u

theorem dist_nil (u : RWord Col) : dist nil u = u.1.length := by
  simp [dist, nil, lcp]

theorem lcp_eq_zero_of_head_ne {c : Col} {l₁ l₂ : List Col}
    (h : (c :: l₁).IsChain (· ≠ ·)) : lcp (c :: l₂) l₁ = 0 := by
  cases l₁ with
  | nil => simp [lcp]
  | cons d ds =>
    have hne : c ≠ d := (List.isChain_cons_cons.mp h).1
    simp [lcp, hne]

/-- `dist` is strictly invariant under left-stepping (`reroot`). -/
theorem dist_step (c : Col) (u v : RWord Col) : dist (u.step c) (v.step c) = dist u v := by
  have hu2 := u.2
  have hv2 := v.2
  simp only [dist, step]
  cases hu : u.1 with
  | nil =>
    cases hv : v.1 with
    | nil => simp [stepList, lcp]
    | cons b bs =>
      rw [hv] at hv2
      by_cases hcb : c = b
      · subst b
        have hz : lcp [c] bs = 0 := lcp_eq_zero_of_head_ne hv2
        simp [stepList, hz, lcp]; omega
      · simp [stepList, hcb, lcp]; omega
  | cons a as =>
    rw [hu] at hu2
    cases hv : v.1 with
    | nil =>
      by_cases hca : c = a
      · subst a
        have hz : lcp as [c] = 0 := by rw [lcp_comm]; exact lcp_eq_zero_of_head_ne hu2
        simp [stepList, hz, lcp]
      · simp [stepList, hca, lcp]
    | cons b bs =>
      rw [hv] at hv2
      by_cases hca : c = a <;> by_cases hcb : c = b
      · subst a; subst b
        have h1 := lcp_le_left as bs
        have h2 := lcp_le_right as bs
        simp [stepList, lcp]; omega
      · subst a
        have hne : c ≠ b := hcb
        have hz : lcp as (c :: b :: bs) = 0 := by
          rw [lcp_comm]; exact lcp_eq_zero_of_head_ne hu2
        simp [stepList, hne, hz, lcp]; omega
      · subst b
        have hne : a ≠ c := Ne.symm hca
        have hz : lcp (c :: a :: as) bs = 0 := lcp_eq_zero_of_head_ne hv2
        simp [stepList, hca, hne, hz, lcp]; omega
      · simp only [stepList, hca, hcb, ↓reduceIte, lcp, List.length_cons]
        have h1 := lcp_le_left (a :: as) (b :: bs)
        have h2 := lcp_le_right (a :: as) (b :: bs)
        by_cases hab : a = b
        · subst hab
          have ha1 := lcp_le_left as bs
          have ha2 := lcp_le_right as bs
          simp [lcp] at h1 h2 ⊢; omega
        · simp [hab]; omega

theorem dist_neighbor (w : RWord Col) (c : Col) : dist w (w.neighbor c) = 1 := by
  -- Reduce to `w = nil` by inducting on `w.1.length` using `dist_step`!
  induction hlen : w.1.length generalizing w with
  | zero =>
    have hw : w = nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    subst hw
    simp [neighbor_nil, dist_nil, single]
  | succ n ih =>
    match hw : w.1 with
    | [] => simp [hw] at hlen
    | a :: rest =>
      have hw' : (w.step a).1 = rest := by simp [step, hw, stepList]
      have hlen' : (w.step a).1.length = n := by rw [hw']; simp [hw] at hlen; exact hlen
      rw [← dist_step a w (w.neighbor c), step_neighbor_comm]
      exact ih (w.step a) hlen'

theorem lcp_triangle (u v w : List Col) : min (lcp u v) (lcp v w) ≤ lcp u w := by
  induction u generalizing v w with
  | nil => simp [lcp]
  | cons a as ih =>
    cases v with
    | nil => simp [lcp]
    | cons b bs =>
      cases w with
      | nil => simp [lcp]
      | cons c cs =>
        simp only [lcp]
        by_cases hab : a = b
        · subst hab
          by_cases hac : a = c
          · subst hac
            simp only [↓reduceIte]
            have := ih bs cs
            omega
          · simp [hac]
        · simp [hab]

theorem dist_triangle (u v w : RWord Col) : dist u w ≤ dist u v + dist v w := by
  have h1 := lcp_le_left u.1 v.1
  have h2 := lcp_le_right u.1 v.1
  have h3 := lcp_le_left v.1 w.1
  have h4 := lcp_le_right v.1 w.1
  have h5 := lcp_le_left u.1 w.1
  have h6 := lcp_le_right u.1 w.1
  have ht := lcp_triangle u.1 v.1 w.1
  simp only [dist]
  omega

/-- Palette size for proper `r`-distance marking in a tree of maximum degree `d` (§3.2):
`1 + d * ∑_{a=0}^{r-1} (d - 1)^a`. -/
def paletteSize (d r : ℕ) : ℕ :=
  1 + d * ∑ a ∈ Finset.range r, (d - 1) ^ a

theorem paletteSize_pos (d r : ℕ) : 0 < paletteSize d r := by
  simp only [paletteSize]; omega

instance instCountable [Countable Col] : Countable (RWord Col) :=
  Subtype.countable

/-- Helper for `ballFinset`: all lists of length `≤ R`. -/
def listsUpTo [Fintype Col] : ℕ → Finset (List Col)
  | 0 => {[]}
  | n + 1 => listsUpTo n ∪ (listsUpTo n).biUnion fun l => Finset.univ.image fun c => c :: l

/-- The finite set of reduced words of length `≤ R` (when `Col` is finite). -/
def ballFinset [Fintype Col] (R : ℕ) : Finset (RWord Col) :=
  (listsUpTo (Col := Col) R).attach.filterMap
    (fun p => if h : p.1.IsChain (· ≠ ·) then some ⟨p.1, h⟩ else none)
    (by
      intro a b c ha hb
      split_ifs at ha hb with h1 h2
      · simp only [Option.mem_def, Option.some.injEq] at ha hb
        have hval : a.1 = b.1 := congrArg (fun w : RWord Col => w.1) (ha.trans hb.symm)
        exact Subtype.ext hval
      · simp at hb
      · simp at ha
      · simp at ha)

theorem mem_ballFinset [Fintype Col] {R : ℕ} {w : RWord Col} (hw : w.1.length ≤ R) :
    w ∈ ballFinset (Col := Col) R := by
  have hmem : ∀ (n : ℕ) (l : List Col), l.length ≤ n → l ∈ listsUpTo (Col := Col) n := by
    intro n
    induction n with
    | zero =>
      intro l hl
      have : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
      subst this; simp [listsUpTo]
    | succ n ih =>
      intro l hl
      cases l with
      | nil => exact Finset.mem_union_left _ (ih [] (Nat.zero_le n))
      | cons c rest =>
        simp only [List.length_cons] at hl
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨rest, ih rest (by omega), ?_⟩)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  simp only [ballFinset, Finset.mem_filterMap]
  refine ⟨⟨w.1, hmem R w.1 hw⟩, Finset.mem_attach _ _, ?_⟩
  simp [w.2]

end RWord
end RWord


end Paper3
