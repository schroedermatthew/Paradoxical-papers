import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Tauto

/-!
# Paper 11: named matchings and walks (Section 4.4)

A graph is presented by named matchings. The matching with name `i` is an involution `t i` of the whole vertex set together with the set `act i`
of its endpoints. It joins `x ∈ act i` to `t i x`, and it fixes the points outside `act i`.

A walk is a list of names. It can be followed from `x` if every step starts in the active set of its name. It is reduced if no edge is
immediately retraced, that is, if consecutive names differ. The graph is a forest if no nonempty reduced walk is closed. This excludes parallel
edges as well.
-/

namespace Paper11

open Set Function

/-- `t` is an involution that respects `s` and fixes the points outside `s`. -/
structure IsInv {X : Type*} (s : Set X) (t : X → X) : Prop where
  invol : ∀ x, t (t x) = x
  maps : ∀ x ∈ s, t x ∈ s
  off : ∀ x, x ∉ s → t x = x

/-- A graph presented by matchings with names in `I`. -/
structure Sys (I X : Type*) where
  act : I → Set X
  t : I → X → X
  inv : ∀ i, IsInv (act i) (t i)

/-- A list of names is reduced if consecutive names differ. -/
def Red {I : Type*} (w : List I) : Prop := w.IsChain (· ≠ ·)

section Red

variable {I : Type*} {i j : I} {u w : List I}

theorem Red.of_cons (h : Red (i :: w)) : Red w := List.IsChain.of_cons h
theorem Red.left (h : Red (u ++ w)) : Red u := (List.isChain_append.1 h).1
theorem Red.right (h : Red (u ++ w)) : Red w := (List.isChain_append.1 h).2.1
theorem Red.reverse (h : Red w) : Red w.reverse := List.isChain_reverse.2 (h.imp fun _ _ => Ne.symm)
theorem red_cons_cons : Red (i :: j :: w) ↔ i ≠ j ∧ Red (j :: w) := List.isChain_cons_cons
theorem red_singleton : Red [i] := List.isChain_singleton i
theorem red_nil : Red ([] : List I) := List.isChain_nil

end Red

namespace Sys

variable {I J X Y : Type*} (M : Sys I X)

/-- The end of a walk. -/
def go : List I → X → X
  | [], x => x
  | i :: w, x => go w (M.t i x)

/-- The walk `w` can be followed from `x`. -/
def Ok : List I → X → Prop
  | [], _ => True
  | i :: w, x => x ∈ M.act i ∧ Ok w (M.t i x)

/-- No nonempty reduced walk of length at most `n` is closed. -/
def NoCyc (n : ℕ) : Prop := ∀ w : List I, w ≠ [] → w.length ≤ n → Red w → ∀ x, M.Ok w x → M.go w x ≠ x

/-- The graph is a forest. -/
def Forest : Prop := ∀ w : List I, w ≠ [] → Red w → ∀ x, M.Ok w x → M.go w x ≠ x

variable {M} {i : I} {u w : List I} {x : X}

@[simp] theorem go_nil : M.go [] x = x := rfl
@[simp] theorem go_cons : M.go (i :: w) x = M.go w (M.t i x) := rfl
@[simp] theorem ok_nil : M.Ok [] x := trivial
@[simp] theorem ok_cons : M.Ok (i :: w) x ↔ x ∈ M.act i ∧ M.Ok w (M.t i x) := Iff.rfl

theorem t_mem (h : x ∈ M.act i) : M.t i x ∈ M.act i := (M.inv i).maps x h
theorem t_t (i : I) (x : X) : M.t i (M.t i x) = x := (M.inv i).invol x

theorem t_mem_iff : M.t i x ∈ M.act i ↔ x ∈ M.act i := ⟨fun h => by have h1 := t_mem h; rwa [t_t] at h1, t_mem⟩

theorem go_append : M.go (u ++ w) x = M.go w (M.go u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih

theorem ok_append : M.Ok (u ++ w) x ↔ M.Ok u x ∧ M.Ok w (M.go u x) := by
  induction u generalizing x with
  | nil => simp
  | cons i u ih => simp only [List.cons_append, ok_cons, ih, go_cons]; tauto

theorem go_reverse_go (w : List I) (x : X) : M.go w.reverse (M.go w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons, go_append, go_cons, go_nil]
    rw [ih, t_t]

theorem go_go_reverse (w : List I) (x : X) : M.go w (M.go w.reverse x) = x := by
  have h := M.go_reverse_go w.reverse x
  rwa [List.reverse_reverse] at h

theorem ok_reverse (h : M.Ok w x) : M.Ok w.reverse (M.go w x) := by
  induction w generalizing x with
  | nil => trivial
  | cons i w ih =>
    rw [List.reverse_cons, ok_append, go_cons]
    exact ⟨ih h.2, by rw [go_reverse_go]; exact ⟨t_mem h.1, trivial⟩⟩

theorem forest_iff : M.Forest ↔ ∀ n, M.NoCyc n :=
  ⟨fun h _ w hw _ => h w hw, fun h w hw => h w.length w hw le_rfl⟩

theorem NoCyc.mono {m n : ℕ} (h : M.NoCyc n) (hmn : m ≤ n) : M.NoCyc m := fun w hw hl => h w hw (hl.trans hmn)

/-- The first step of a walk that ends with the name `i` starts in the active set; the last step ends in the active set of its name. -/
theorem go_concat_mem (h : M.Ok (w ++ [i]) x) : M.go (w ++ [i]) x ∈ M.act i := by
  rw [ok_append] at h
  rw [go_append]
  exact t_mem h.2.1

/-- Names whose active set is empty do not occur in walks. -/
theorem mem_act_of_ok (h : M.Ok w x) : ∀ i ∈ w, (M.act i).Nonempty := by
  induction w generalizing x with
  | nil => simp
  | cons j w ih =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨x, h.1⟩
    · exact ih h.2 i hi

/-- Two systems that agree along the walk have the same walk. -/
theorem ok_congr {M' : Sys I X} (hw : ∀ i ∈ w, M'.act i = M.act i ∧ M'.t i = M.t i) : (M'.Ok w x ↔ M.Ok w x) ∧ M'.go w x = M.go w x := by
  induction w generalizing x with
  | nil => simp
  | cons j w ih =>
    obtain ⟨h1, h2⟩ := hw j List.mem_cons_self
    have h3 := @ih (M.t j x) fun i hi => hw i (List.mem_cons_of_mem j hi)
    simp only [ok_cons, go_cons, h1, h2, h3.1, h3.2, and_self]

/-! ### Images of walks -/

/-- A map of spaces and a map of names that take edges to edges take walks to walks. -/
theorem walk_map {N : Sys J Y} {f : X → Y} {c : I → J} (h1 : ∀ i, ∀ x ∈ M.act i, f x ∈ N.act (c i))
    (h2 : ∀ i, ∀ x ∈ M.act i, f (M.t i x) = N.t (c i) (f x)) (h : M.Ok w x) : N.Ok (w.map c) (f x) ∧ N.go (w.map c) (f x) = f (M.go w x) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    obtain ⟨h3, h4⟩ := h
    have h5 := ih h4
    rw [List.map_cons, ok_cons, go_cons, go_cons, ← h2 i x h3]
    exact ⟨⟨h1 i x h3, h5.1⟩, h5.2⟩

/-- Along a walk that can be followed the images of consecutive names differ, if distinct names with the same image have disjoint active
sets. -/
theorem red_map {c : I → J} (hc : ∀ i j, i ≠ j → c i = c j → Disjoint (M.act i) (M.act j)) (hw : Red w) (h : M.Ok w x) : Red (w.map c) := by
  induction w generalizing x with
  | nil => exact red_nil
  | cons i w ih =>
    rcases w with _ | ⟨j, w⟩
    · exact red_singleton
    · obtain ⟨h1, h2⟩ := red_cons_cons.1 hw
      rw [List.map_cons, List.map_cons, red_cons_cons]
      refine ⟨fun e => ?_, ih h2 h.2⟩
      exact disjoint_left.1 (hc i j h1 e) (t_mem h.1) h.2.1

/-- **Pulling back.** A forest pulls back along a map of spaces and a map of names that is injective on the names active at one point. -/
theorem NoCyc.pullback {N : Sys J Y} {n : ℕ} (hN : N.NoCyc n) (f : X → Y) (c : I → J)
    (hc : ∀ i j, i ≠ j → c i = c j → Disjoint (M.act i) (M.act j)) (h1 : ∀ i, ∀ x ∈ M.act i, f x ∈ N.act (c i))
    (h2 : ∀ i, ∀ x ∈ M.act i, f (M.t i x) = N.t (c i) (f x)) : M.NoCyc n := fun w hw hl hr x hx hcl => by
  obtain ⟨h3, h4⟩ := walk_map h1 h2 hx
  refine hN (w.map c) (by simpa using hw) (by simpa using hl) (red_map hc hr hx) (f x) h3 ?_
  rw [h4, hcl]

theorem Forest.pullback {N : Sys J Y} (hN : N.Forest) (f : X → Y) (c : I → J)
    (hc : ∀ i j, i ≠ j → c i = c j → Disjoint (M.act i) (M.act j)) (h1 : ∀ i, ∀ x ∈ M.act i, f x ∈ N.act (c i))
    (h2 : ∀ i, ∀ x ∈ M.act i, f (M.t i x) = N.t (c i) (f x)) : M.Forest :=
  forest_iff.2 fun n => (forest_iff.1 hN n).pullback f c hc h1 h2

/-- **Lifting.** If every edge of `N` at the image of a point lifts to an edge of `M`, then walks of `N` lift to walks of `M`. -/
theorem walk_lift {N : Sys J X} {c : I → J} (h1 : ∀ j, ∀ x ∈ N.act j, ∃ i, c i = j ∧ x ∈ M.act i ∧ M.t i x = N.t j x) {w : List J}
    (h : N.Ok w x) : ∃ w' : List I, w'.map c = w ∧ M.Ok w' x ∧ M.go w' x = N.go w x := by
  induction w generalizing x with
  | nil => exact ⟨[], rfl, trivial, rfl⟩
  | cons j w ih =>
    obtain ⟨i, h2, h3, h4⟩ := h1 j x h.1
    obtain ⟨w', h5, h6, h7⟩ := ih h.2
    exact ⟨i :: w', by rw [List.map_cons, h2, h5], ⟨h3, by rw [h4]; exact h6⟩, by rw [go_cons, h4, h7]; rfl⟩

theorem red_of_map {c : I → J} (h : Red (w.map c)) : Red w := by
  induction w with
  | nil => exact red_nil
  | cons i w ih =>
    rcases w with _ | ⟨j, w⟩
    · exact red_singleton
    · rw [List.map_cons, List.map_cons, red_cons_cons] at h
      exact red_cons_cons.2 ⟨fun e => h.1 (congrArg c e), ih h.2⟩

/-- **Merging names.** If every edge of `N` is an edge of `M` with a name over its name, then `N` inherits the absence of cycles from `M`. -/
theorem NoCyc.merge {N : Sys J X} {n : ℕ} (hM : M.NoCyc n) (c : I → J)
    (h1 : ∀ j, ∀ x ∈ N.act j, ∃ i, c i = j ∧ x ∈ M.act i ∧ M.t i x = N.t j x) : N.NoCyc n := fun w hw hl hr x hx hcl => by
  obtain ⟨w', rfl, h3, h4⟩ := walk_lift h1 hx
  exact hM w' (by simpa using hw) (by simpa using hl) (red_of_map hr) x h3 (h4.trans hcl)

theorem Forest.merge {N : Sys J X} (hM : M.Forest) (c : I → J)
    (h1 : ∀ j, ∀ x ∈ N.act j, ∃ i, c i = j ∧ x ∈ M.act i ∧ M.t i x = N.t j x) : N.Forest :=
  forest_iff.2 fun n => (forest_iff.1 hM n).merge c h1

end Sys

end Paper11
