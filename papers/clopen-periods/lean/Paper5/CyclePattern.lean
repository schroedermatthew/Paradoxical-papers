import Paper5.TwoForestsCycles

/-! The one-cycle calculation in §8.2, equation (20). -/

noncomputable section
namespace Paper5.Arrows
open Classical

variable {V C : Type}

/-- Apply the prescribed splits to the moment function, with the vertices
in `s` already required to have zero bit. -/
def patternWeight (q : V → Bool) (w : Finset V → ℤ) : List V → Finset V → ℤ
  | [], s => w s
  | v :: l, s =>
    if q v then patternWeight q w l s - patternWeight q w l (insert v s)
    else patternWeight q w l (insert v s)

variable (D : V → Bool → C → V) (q : V → Bool)

private theorem clear_pattern (l : List V) (s : Finset V)
    (h : Clear D (l.toFinset ∪ s)) :
    patternWeight q (moment D) l s = if Zeros q l.toFinset then 1 else 0 := by
  induction l generalizing s with
  | nil =>
    have hs : Clear D s := by simpa using h
    simp [patternWeight, moment, hs, Zeros]
  | cons v l ih =>
    have hl : Clear D (l.toFinset ∪ s) := by
      intro t ht
      exact h t (ht.trans (by simp))
    have hr : Clear D (l.toFinset ∪ insert v s) := by simpa using h
    cases hv : q v <;> simp [patternWeight, ih s hl, ih _ hr, Zeros, hv]

/-- A critical cycle is minimal among sets containing a critical cycle.
On its proper subsets the moment is one, and on the cycle itself it is zero. -/
theorem cycle_pattern (l : List V) (hd : l.Nodup) (hc : ¬Clear D l.toFinset)
    (hm : ∀ s, s ⊂ l.toFinset → Clear D s) :
    patternWeight q (moment D) l ∅ =
      (if Zeros q l.toFinset then 1 else 0) - (-1 : ℤ) ^ (l.filter q).length := by
  suffices aux : ∀ (u : List V) (s : Finset V), u.Nodup → Disjoint u.toFinset s →
      u.toFinset ∪ s = l.toFinset →
      patternWeight q (moment D) u s =
        (if Zeros q u.toFinset then 1 else 0) - (-1 : ℤ) ^ (u.filter q).length from
    aux l ∅ hd (by simp) (by simp)
  intro u
  induction u with
  | nil =>
    intro s _ _ he
    have hs : s = l.toFinset := by simpa using he
    simp [patternWeight, moment, hs, hc, Zeros]
  | cons v u ih =>
    intro s hu hdis he
    obtain ⟨hv, hu⟩ := List.nodup_cons.mp hu
    rw [List.toFinset_cons, Finset.disjoint_insert_left] at hdis
    have hsmall : Clear D (u.toFinset ∪ s) := by
      apply hm
      rw [← he]
      refine ⟨by simp, fun h => ?_⟩
      have hh : v ∈ u.toFinset ∪ s := h (by simp)
      simp [hv, hdis.1] at hh
    have hlarge := ih (insert v s) hu
      (Finset.disjoint_insert_right.mpr ⟨by simpa using hv, hdis.2⟩) (by simpa using he)
    cases hq : q v <;>
      simp [patternWeight, clear_pattern D q u s hsmall, hlarge, Zeros, hq, pow_succ]

end Paper5.Arrows
