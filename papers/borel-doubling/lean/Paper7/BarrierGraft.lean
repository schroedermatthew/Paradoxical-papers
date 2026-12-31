import Paper7.TreeSpace

/-!
# Paper 7 §8.3. Independent variation of the two halves of an actual tree

Lift to reduced positions, carrying along the parity coordinate needed by
the tree coding. Keep every branch on one side of the distinguished edge
from the first tree and every branch on the other side from the second.
-/

noncomputable section

open Paper7.Threshold Paper7.TreeGame Paper2.Rooted Paper2.Marks Position Classical

namespace Paper7.Barrier

variable {n : ℕ}

/-- Agreement of the first d layers, with color c leading back to the
other half. The zero-layer test has no content. -/
def Half : ℕ → Palette n → X n → X n → Prop
  | 0, _, _, _ => True
  | d+1, c, x, y => star x = star y ∧
      ∀ i, i ≠ c → (star x).has i → Half d i (turn i x) (turn i y)

def Near (d : ℕ) (c : Palette n) (x y : X n) :=
  Half d c x y ∧ Half d c (turn c x) (turn c y)

theorem Half.symm {d : ℕ} {c : Palette n} {x y : X n}
    (h : Half d c x y) : Half d c y x := by
  induction d generalizing c x y with
  | zero => trivial
  | succ d ih =>
    obtain ⟨e,h⟩ := h
    exact ⟨e.symm,fun i hi ha => ih (h i hi (e.symm ▸ ha))⟩

theorem Half.trans {d : ℕ} {c : Palette n} {x y z : X n}
    (h : Half d c x y) (k : Half d c y z) : Half d c x z := by
  induction d generalizing c x y z with
  | zero => trivial
  | succ d ih =>
    obtain ⟨e,h⟩ := h
    obtain ⟨r,k⟩ := k
    exact ⟨e.trans r,fun i hi ha => ih (h i hi ha) (k i hi (e ▸ ha))⟩

theorem Half.drop {d : ℕ} {c : Palette n} {x y : X n}
    (h : Half (d+1) c x y) : Half d c x y := by
  induction d generalizing c x y with
  | zero => trivial
  | succ d ih =>
    obtain ⟨e,h⟩ := h
    exact ⟨e,fun i hi ha => ih (h i hi ha)⟩

theorem Near.flip {d : ℕ} {c : Palette n} {x y : X n}
    (h : Near d c x y) : Near d c (turn c x) (turn c y) :=
  ⟨h.2, by rw [TreeGame.invol, TreeGame.invol]; exact h.1⟩

/-- Reorient a pair of agreeing half-neighborhoods toward another edge. -/
theorem Near.reorient {d : ℕ} {c : Palette n} {x y : X n}
    (h : Half (d+1) c x y) (back : Half d c (turn c x) (turn c y))
    (i : Palette n) : Half (d+1) i x y := by
  obtain ⟨e,h⟩ := h
  refine ⟨e,fun j _ hj => ?_⟩
  by_cases hjc : j = c
  · subst j
    exact back
  exact h j hjc hj

theorem Near.step {d : ℕ} {c : Palette n} {x y : X n}
    (h : Near (d+1) c x y) (i : Palette n) : Near d c x y ∧ Near d i (turn i x) (turn i y) := by
  have self : Near d c x y := ⟨h.1.drop,h.2.drop⟩
  refine ⟨self,?_⟩
  by_cases active : (star x).has i
  · by_cases e : i = c
    · subst i
      exact self.flip
    have hr : Near d i x y := ⟨(Near.reorient h.1 self.2 i).drop, h.1.2 i e active⟩
    exact hr.flip
  · have hy : ¬(star y).has i := by rw [← h.1.1]; exact active
    rw [absent active,absent hy]
    have hi := (Near.reorient h.1 self.2 i).drop
    exact ⟨hi,by rw [absent active,absent hy]; exact hi⟩

/-- Full finite-ball observations follow from agreement on both halves. -/
theorem Near.observation {d : ℕ} {c : Palette n} {x y : X n}
    (h : Near d c x y) (w : List (Palette n)) (hw : w.length < d) :
    x.val w = y.val w := by
  induction w using List.reverseRecOn generalizing d c x y with
  | nil =>
    cases d with
    | zero => omega
    | succ d => exact h.1.1
  | append_singleton w i ih =>
    cases d with
    | zero => omega
    | succ d =>
      exact ih (h.step i).2 (by simpa using hw)

section Graft

variable (c : Palette n) (x y : X n)

private def source (w : List (Palette n)) := if w.getLast? = some c then y else x

private def label (w : List (Palette n)) : Star n × Bool :=
  (star (walk turn w (source c x y w)), decide (w.length % 2 = 1))

private theorem change_root (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc)
    (i : Palette n) (w : List (Palette n))
    (h : (label c x y w).1.has i ∨ (label c x y (i::w)).1.has i) :
    (D n).Fits (label c x y w) i (label c x y (i::w)) := by
  apply fits
  · by_cases same : source c x y (i::w) = source c x y w
    · simp only [label, same, walk, List.foldr_cons] at h ⊢
      rcases h with hl | hr
      · exact arrow hl
      · have o := (arrow hr).flip
        rw [TreeGame.invol] at o
        exact o
    · cases w with
      | nil =>
        have he : i = c := by
          by_contra ne
          simp [source, ne] at same
        subst i
        simpa [label,source,walk] using
          (show Opp (star x) c (star (turn c y)) from .inr ⟨hx,(linked' y c).mp hy⟩)
      | cons j w => exact (same rfl).elim
  · simp only [List.length_cons,ne_eq,decide_eq_decide]
    omega

private theorem valid (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc) :
    (D n).ValidLabels (fun w => label c x y w.val) := by
  rintro i ⟨w,hw⟩ hi
  cases w with
  | nil => exact change_root c x y hx hy i [] (.inl hi)
  | cons j w =>
    by_cases eq : i = j
    · subst j
      have h := change_root c x y hx hy i w (.inr hi)
      simpa [push,pushList] using h.swap
    · simpa [push,pushList,eq] using change_root c x y hx hy i (j::w) (.inl hi)

/-- Project the tree assembled from the chosen labels, at any reduced position. -/
private def graftAt (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc)
    (w : Position (Palette n)) : X n :=
  let L := fun z : Position (Palette n) => label c x y z.val
  forget ((D n).fromAction ((D n).advance L) L (fun _ => false)
    ((D n).advance_invol (valid c x y hx hy))
    (fun _ _ h => ite_eq_right h)
    (fun i z h => by
      rw [show (D n).advance L i z = push i z from ite_eq_left h]
      have a := valid c x y hx hy i z h
      exact ⟨a.2.1,a.2.2.1,a.2.2.2.1⟩) w)

private theorem at_star (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc)
    (w : Position (Palette n)) :
    star (graftAt c x y hx hy w) = (label c x y w.val).1 := rfl

private theorem at_turn (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc)
    (w : Position (Palette n)) (i : Palette n)
    (h : (star (graftAt c x y hx hy w)).has i) :
    turn i (graftAt c x y hx hy w) = graftAt c x y hx hy (push i w) := by
  let L := fun z : Position (Palette n) => label c x y z.val
  apply Subtype.ext
  funext t
  change (L (walk ((D n).advance L) (t ++ [i]) w)).1 =
    (L (walk ((D n).advance L) t (push i w))).1
  rw [walk_append]
  have step : walk ((D n).advance L) [i] w = push i w := ite_eq_left h
  rw [step]

private theorem graft_half (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc)
    (d : ℕ) (w : Position (Palette n)) (j : Palette n)
    (hj : w.val.head?.getD c = j) :
    Half d j (graftAt c x y hx hy w) (walk turn w.val (source c x y w.val)) := by
  induction d generalizing w j with
  | zero => trivial
  | succ d ih =>
    refine ⟨rfl,fun i hi ha => ?_⟩
    have e : (push i w).val = i::w.val ∧ source c x y (i::w.val) = source c x y w.val := by
      obtain ⟨_|⟨k,t⟩,hw⟩ := w
      · change c = j at hj
        subst j
        simp [push,pushList,source,hi]
      · change k = j at hj
        subst j
        exact ⟨by simp [push,pushList,hi],rfl⟩
    have a := ih (push i w) i (by rw [e.1]; rfl)
    rw [e.1,e.2] at a
    rw [at_turn c x y hx hy w i ha]
    exact a

/-- The two half-trees through the edge can be freely spliced. -/
theorem splice (hx : c ∈ (star x).inc) (hy : c ∈ (star y).inc) :
    ∃ z : X n, c ∈ (star z).inc ∧
      (∀ d, Half d c z x) ∧ ∀ d, Half d c (turn c z) (turn c y) := by
  let z := graftAt c x y hx hy root
  have hz : c ∈ (star z).inc := hx
  refine ⟨z,hz,fun d => graft_half c x y hx hy d root c rfl,fun d => ?_⟩
  rw [show turn c z = _ from at_turn c x y hx hy root c (.inl hz)]
  have h := graft_half c x y hx hy d (push c root) c rfl
  simpa [push,pushList,root,source,walk] using h

end Graft
end Paper7.Barrier
