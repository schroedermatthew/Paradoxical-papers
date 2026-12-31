import Paper7.FineCutDecorJoin

/-! # Paper 7 §§11.2 and 13.1. The simple-edge game on arrays -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Function
open Paper7.Arrays.Example (Γ T)
namespace Paper7.TreeGame.Fine.Decor
variable {n r : ℕ} [NeZero n]

open Center in
def presentation (n : ℕ) [NeZero n] : Array.Presentation n where
  atHead c a b := array (head c a b)
  borel c := continuous_array.measurable.comp (measurable_head c)
  simple c a b := simple _ c (head_in c a b)
  join I O hi ho hd := by
    let s : Star n := ⟨I,O,hi,ho,hd⟩
    obtain ⟨d,h⟩ := Finset.card_pos.mp (show 0 < O.card by omega)
    have hd' : s.has d := .inr h
    refine ⟨view s,fun u => ⟨array (forget (tree s d u)),?_,?_,?_⟩⟩
    · intro c hc
      have er : role s c = true := decide_eq_true hc
      rw [← common s u (.inl hc : s.has c) hd']
      simp only [tree,run,er,ite_true,head]
    · intro c hc
      have er : role s c = false := decide_eq_false (fun hi => s.unique hi hc)
      rw [← common s u (.inr hc : s.has c) hd',← array_turn,turn_forget,tree]
      have other := (kinds n).other (extend n) c (role s c) (run s c u)
      change (rules n).turn c _ = _ at other
      rw [other]
      simp only [run,er,Bool.not_false,Bool.false_eq_true,ite_false,head]
    · intro c a b
      rw [← array_turn,reflection s u hd' (i := c) (fun h => h.elim a b)]

end Paper7.TreeGame.Fine.Decor

namespace Paper7.TreeGame.Fine

/-- §13.1 on the full array space. The game permits decorated stars with
arbitrary compatible loop counts, both orientations and multiple arrows
on the same edge. Only its distinguished edge is required to be simple. -/
theorem arrays {n r : ℕ} [NeZero n] (hn : 2 ≤ n) (f : T n → T n)
    (mf : Measurable f) (hi : Injective f)
    (h : ∀ x, ∃ w : List (Palette n), w.length ≤ r ∧ (w.map generator).prod • x = f x) :
    ∃ s : Choice n r f, ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower ((Decor.presentation n).game s t) c (b t c) ∧
        Upper ((Decor.presentation n).game s t) c (b t c)) ∧ FineCut r b :=
  (Decor.presentation n).arrays hn mf hi h

end Paper7.TreeGame.Fine
