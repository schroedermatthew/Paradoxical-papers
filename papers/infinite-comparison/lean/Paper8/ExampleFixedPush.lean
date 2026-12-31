import Paper8.ExampleWords
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! §10.1. A nonempty reduced word lengthens every common initial
segment by at least one letter, provided there is no cancellation at
the join. This also records the first letter of every image. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

def Agree (x y : Space) (n : ℕ) : Prop := ∀ i ≤ n, read x i = read y i

/-- Outside the cylinder beginning in b, the image begins in a
and agreement of initial segments improves. -/
def Push (g : Q) (a b : Letter) : Prop :=
  (∀ x, read x 0 ≠ b → read (g • x) 0 = a) ∧
  ∀ (x y : Space) (n : ℕ), read x 0 ≠ b → read y 0 ≠ b → Agree x y n →
    Agree (g • x) (g • y) (n+1)

theorem letter_push (a : Letter) : Push (step a) a (flip a) := by
  refine ⟨fun x hx => (prepend x a hx).1,?_⟩
  intro x y n hx hy h i hi
  cases i with
  | zero => rw [(prepend x a hx).1,(prepend y a hy).1]
  | succ i =>
    rw [(prepend x a hx).2,(prepend y a hy).2]
    exact h i (Nat.le_of_succ_le_succ hi)

theorem Push.left {g : Q} {a b : Letter} (p : Push g a b)
    (c : Letter) (hne : a ≠ flip c) : Push (step c * g) c b := by
  have ok (x : Space) (h : read x 0 ≠ b) : read (g • x) 0 ≠ flip c := by
    rwa [p.1 _ h]
  constructor
  · intro x hx
    rw [mul_smul]
    exact (letter_push c).1 _ (ok _ hx)
  · intro x y n hx hy h
    rw [mul_smul,mul_smul]
    exact (letter_push c).2 _ _ _ (ok _ hx) (ok _ hy) (fun i hi =>
      p.2 x y n hx hy h i (Nat.le_succ_of_le hi))

def evalWord (w : List Letter) : Q := freeEquiv (FreeGroup.mk w)

theorem separated {a b : Letter} (h : a.1 = b.1 → a.2 = b.2) : b ≠ flip a := by
  intro e
  subst b
  have t := h rfl
  simp [flip] at t

theorem word_push {w : List Letter} {a z : Letter} (hr : FreeGroup.IsReduced w)
    (ha : w.head? = some a) (hz : w.getLast? = some z) :
    Push (evalWord w) a (flip z) := by
  induction w generalizing a with
  | nil => simp at ha
  | cons k w ih =>
    obtain rfl : k = a := Option.some.inj ha
    cases w with
    | nil =>
      obtain rfl : k = z := Option.some.inj hz
      exact letter_push k
    | cons l w =>
      obtain ⟨h,ht⟩ := FreeGroup.isReduced_cons_cons.mp hr
      have he : evalWord (k :: l :: w) = step k * evalWord (l :: w) := by
        rw [step,evalWord,evalWord,← map_mul,FreeGroup.mul_mk]
        rfl
      rw [he]
      exact (ih (a := l) ht rfl hz).left _ (separated h)

end Paper8.Ends
