import ExceptionalSets.Chart

/-! # §4.1. Record paths as ordered lists of traversed edges -/

noncomputable section
open Set
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}

abbrev Edges (p : ℕ) [Fact p.Prime] := List (ℤ_[p] × ℤ_[p])

def backwards (l : Edges p) : Edges p := l.reverse.map Prod.swap

theorem backwards_twice (l : Edges p) : backwards (backwards l) = l := by
  simp [backwards,List.map_reverse,List.map_map,Function.comp_def]

def Path.edges (w : Path T) (x : ℤ_[p]) : Edges p :=
  List.ofFn fun i : Fin w.len => (w.atTime i.val x,w.atTime (i.val+1) x)

theorem Path.edges_join (u v : Path T) (x : ℤ_[p]) :
    (u.join v).edges x = u.edges x ++ v.edges (u.atTime u.len x) := by
  apply List.ext_getElem
  · simp [Path.edges,Path.join]
  intro i h k
  by_cases a : i < u.len
  · rw [List.getElem_append_left (by simpa [Path.edges])]
    simp [Path.edges,Path.join,a.le,a]
  · rw [List.getElem_append_right (by simp [Path.edges]; omega)]
    by_cases b : i = u.len
    · subst i
      simp [Path.edges,Path.join,v.start]
    · have lt : u.len < i := by omega
      simp [Path.edges,Path.join,not_le.mpr lt,a,
        show i+1-u.len = i-u.len+1 by omega]

theorem Path.edges_rev (u : Path T) (x : ℤ_[p]) :
    u.rev.edges x = backwards (u.edges ((u.atTime u.len).symm x)) := by
  apply List.ext_getElem
  · simp [Path.edges,Path.rev,backwards]
  intro i h k
  have lt : i < u.len := by simpa [Path.edges,Path.rev] using h
  simp only [Path.edges,Path.rev,backwards,List.getElem_map,List.getElem_reverse,
    List.getElem_ofFn,List.length_ofFn,Homeomorph.trans_apply,Prod.swap]
  rw [show u.len - 1 - i + 1 = u.len - i by omega,
    show u.len - (i + 1) = u.len - 1 - i by omega]

/-- A constraint on the entire ordered path, stable under the three
operations used to build the next scale. -/
structure Program (p : ℕ) [Fact p.Prime] where
  accepts : Edges p → Prop
  idle : accepts []
  join : ∀ {a b}, accepts a → accepts b → accepts (a ++ b)
  reverse : ∀ {a}, accepts a → accepts (backwards a)

def Program.free (p : ℕ) [Fact p.Prime] : Program p where
  accepts _ := True
  idle := trivial
  join _ _ := trivial
  reverse _ := trivial

/-- Each member is a literal concatenation of earlier forward or backward
traversals. When matched with a path, the shared endpoints are its vertices. -/
inductive Assembled (a b : ℤ_[p] → Path T) : Edges p → Prop where
  | idle : Assembled a b []
  | left (x) : Assembled a b ((a x).edges x)
  | right (x) : Assembled a b ((b x).edges x)
  | leftBack (x) : Assembled a b (backwards ((a x).edges x))
  | rightBack (x) : Assembled a b (backwards ((b x).edges x))
  | join {l k} : Assembled a b l → Assembled a b k → Assembled a b (l ++ k)

theorem Assembled.reverse {a b : ℤ_[p] → Path T} {l : Edges p} (h : Assembled a b l) :
    Assembled a b (backwards l) := by
  induction h with
  | idle => exact .idle
  | left x => exact .leftBack x
  | right x => exact .rightBack x
  | leftBack x => rw [backwards_twice]; exact .left x
  | rightBack x => rw [backwards_twice]; exact .right x
  | join _ _ i j =>
    rw [backwards,List.reverse_append,List.map_append]
    exact .join j i

def pieces (a b : ℤ_[p] → Path T) : Program p where
  accepts := Assembled a b
  idle := .idle
  join := Assembled.join
  reverse := Assembled.reverse

end ExceptionalSets
