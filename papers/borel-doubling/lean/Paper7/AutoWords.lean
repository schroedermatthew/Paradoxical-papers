import Paper7.AutoReturn
import Paper7.AutoMarks

/-!
# Paper 7, §9.1. Words for forward and reverse traversal

A letter records a parent move or the inverse of a child label. The command
at a port reads the local ordering from a finite table. The evaluator stops
at the vertex position. At most four letters are needed for a first return.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Port Pairing

variable {I X : Type}

abbrev Letter (I : Type) := Bool × I

def act (g : I → X ≃ X) (e : Letter I) (x : X) : X :=
  if e.1 then g e.2 x else (g e.2).symm x

def incoming (e : Letter I) : Port I := if e.1 then child e.2 else up

theorem incoming_ne (e : Letter I) : incoming e ≠ here := by unfold incoming; split <;> simp

def read (g : I → X ≃ X) : List (Letter I) → X → X
  | [], x => x
  | e :: w, x => read g w (act g e x)

/-- Stop at the vertex or record one letter and continue. -/
def plan (g : I → X ≃ X) (d : X → Port I → Option (Letter I)) :
    ℕ → X → Port I → List (Letter I)
  | 0, _, _ => []
  | n+1, x, p =>
    match d x p with
    | none => []
    | some e => e :: plan g d n (act g e x) (incoming e)

theorem plan_length (g : I → X ≃ X) (d : X → Port I → Option (Letter I))
    (n : ℕ) (x : X) (p : Port I) : (plan g d n x p).length ≤ n := by
  induction n generalizing x p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [plan]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

abbrev Deck (I : Type) := I × (I → I) × ℕ × ℕ

def deck (g : I → X ≃ X) (a : X → I) (c : X → ℕ) (x : X) : Deck I :=
  (a x,fun i => a ((g i).symm x),c x,follow g a c x)

variable [Fintype I] [LinearOrder I]

def instruction (z : Deck I) (u : Port I) : Option (Letter I) :=
  match turn (Finset.univ.filter fun i => z.2.1 i = i) z.2.2.1 z.2.2.2 u with
  | here => none
  | up => some (true,z.1)
  | child i => some (false,i)

def command (g : I → X ≃ X) (a : X → I) (c : X → ℕ) (x : X) :=
  instruction (deck g a c x)

def words (g : I → X ≃ X) (a : X → I) (c : X → ℕ) (x : X) : List (Letter I) :=
  plan g (command g a c) 4 x here

namespace Tree

variable (T : Tree I X)

abbrev cmd := command T.g T.a T.c
abbrev word := words T.g T.a T.c

theorem step_spec (x : X) (p : Port I) : T.step (x,p) =
    match T.cmd x p with
    | none => (x,here)
    | some e => (act T.g e x,incoming e) := by
  have he : T.cmd x p =
      match T.spin x p with
      | here => none
      | up => some (true,T.a x)
      | child i => some (false,i) := rfl
  rw [he]
  change T.jump (x,T.spin x p) = _
  cases T.spin x p <;> rfl

theorem plan_seek (n : ℕ) (x : X) (p : Port I)
    (hz : T.good (x,p)) (hb : T.budget (x,p) ≤ n) :
    read T.g (plan T.g T.cmd n x p) x = (T.seek n (x,p)).1 := by
  induction n generalizing x p with
  | zero =>
    have hs : (T.step (x,p)).2 = here := T.seek_here 0 _ hz hb
    rw [plan, read, seek, T.step_spec]
    rw [T.step_spec] at hs
    cases he : T.cmd x p with
    | none => rfl
    | some e =>
      rw [he] at hs
      exact (incoming_ne e hs).elim
  | succ n ih =>
    rw [plan, seek]
    cases he : T.cmd x p with
    | none => simp [T.step_spec,he,read]
    | some e =>
      have hstep : T.step (x,p) = (act T.g e x,incoming e) := by rw [T.step_spec, he]
      have hn : (T.step (x,p)).2 ≠ here := by rw [hstep]; exact incoming_ne e
      have he' := Nat.le_of_lt_succ (lt_of_lt_of_le (T.budget_decreases hz hn) hb)
      have hg := T.step_good hz
      rw [hstep] at hg he'
      rw [ite_eq_right hn, hstep]
      exact ih _ _ hg he'

theorem read_word (x : X) : read T.g (T.word x) x = T.next x :=
  T.plan_seek 4 x here (here_mem _) le_rfl

theorem word_length (x : X) : (T.word x).length ≤ 4 := plan_length _ _ _ _ _

end Tree

end Paper7.Auto

