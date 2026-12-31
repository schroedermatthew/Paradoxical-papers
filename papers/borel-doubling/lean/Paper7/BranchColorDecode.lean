import Paper7.BranchColorBase

/-!
# Paper 7, §13.2. Decoding a finite branch from its terminal type

At a child the arriving color lies outside the next palette. It is the
only incident color outside that palette. Thus the rooted type determines
both the last child position and the rooted type of the previous vertex.
-/

open Paper7.Threshold Function Set

namespace Paper7.TreeGame.Garden.Coloring

variable {n : ℕ} (P : Coloring n)

/-- The parent color remains visible in the current rooted type. -/
theorem Legal.root {x : X n} {d : ℕ} {c : Palette n} {w : List (Fin (2*n))}
    (h : P.Legal x d c w) : ∃ r, star x = P.starAt d c r := by
  cases w with
  | nil => exact h
  | cons i w => exact h.1

theorem previous_outside (d : ℕ) (i : Fin (2*n)) :
    P.paint d i ∉ range (P.paint (d+1)) := by
  rintro ⟨j,h⟩
  exact P.sep d i j h.symm

/-- If two valid child stars at the same depth agree, then so do the
child positions. This does not require any hypothesis on the orientations. -/
theorem decode_index (d : ℕ) {i j : Fin (2*n)} {x y : X n} {u v : List (Fin (2*n))}
    (a : P.Legal x (d+1) (P.paint d i) u)
    (b : P.Legal y (d+1) (P.paint d j) v) (e : x = y) : i = j := by
  obtain ⟨r,hr⟩ := Legal.root P a
  obtain ⟨s,hs⟩ := Legal.root P b
  have h : (star x).has (P.paint d i) := by
    rw [hr]
    exact P.has _ _ _ (P.previous_outside d i)
  rw [e,hs] at h
  obtain he|he := (P.list _ _ _ (P.previous_outside d j) _).mp h
  · exact P.inj d he
  · exact (P.previous_outside d i he).elim

/-- Stronger inductive form: the endpoint determines even the starting
rooted type, with no need to prescribe the first parent color. -/
theorem decode {x y : X n} {d : ℕ} {c k : Palette n} {u v : List (Fin (2*n))}
    (a : P.Legal x d c u) (b : P.Legal y d k v) (e : u.length = v.length)
    (eq : P.walk x d u = P.walk y d v) : x = y ∧ u = v := by
  induction u generalizing x y d c k v with
  | nil =>
    obtain rfl : v = [] := List.length_eq_zero_iff.mp e.symm
    exact ⟨eq,rfl⟩
  | cons i u ih =>
    cases v with
    | nil => simp at e
    | cons j v =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      obtain ⟨first,rest⟩ := ih a.2 b.2 e eq
      obtain rfl : i = j := P.decode_index d a.2 b.2 first
      exact ⟨(invol (P.paint d i)).injective first,congrArg (List.cons i) rest⟩

end Paper7.TreeGame.Garden.Coloring
