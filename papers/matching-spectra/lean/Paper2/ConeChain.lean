import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Basic.Countable.Defs

/-!
A countable succession of injective additive maps. We use the directed
limit to retain the solutions of all previously processed equations.
-/
noncomputable section
namespace Paper2.Ambient

structure Cone where
  M : Type
  [add : AddCommMonoid M]
  [small : Countable M]
  conical : ∀ x y : M, x + y = 0 → x = 0 ∧ y = 0

attribute [instance] Cone.add Cone.small

structure Chain where
  C : ℕ → Cone
  step : ∀ n, (C n).M →+ (C (n+1)).M
  inj : ∀ n, Function.Injective (step n)

namespace Chain
variable (S : Chain)

abbrev Obj (n : ℕ) := (S.C n).M

def push (i j : ℕ) (h : i ≤ j) : S.Obj i →+ S.Obj j :=
  Nat.leRec (motive := fun j _ => S.Obj i →+ S.Obj j)
    (.id _) (fun k _ f => (S.step k).comp f) h

@[simp] theorem push_self (n) (x : S.Obj n) : S.push n n le_rfl x = x := by
  unfold push
  rw [Nat.leRec_self]
  rfl

theorem push_next {i j : ℕ} (h : i ≤ j) (x : S.Obj i) :
    S.push i (j+1) (by omega) x = S.step j (S.push i j h x) := by
  unfold push
  rw [Nat.leRec_succ _ _ h]
  rfl

theorem push_inj (i j : ℕ) (h : i ≤ j) : Function.Injective (S.push i j h) := by
  induction h with
  | refl => exact fun _ _ hx => by simpa using hx
  | @step n hn ih =>
    intro x y e
    rw [S.push_next hn,S.push_next hn] at e
    exact ih (S.inj n e)

instance directed : DirectedSystem S.Obj (S.push · · ·) where
  map_self := by intro i x; exact S.push_self i x
  map_map := by
    intro k j i h g x
    induction g with
    | refl => exact S.push_self _ _
    | @step n hn ih =>
      rw [S.push_next hn,ih,S.push_next (h.trans hn)]

abbrev Lim := DirectLimit S.Obj S.push

def inc (n : ℕ) : S.Obj n →+ S.Lim where
  toFun x := ⟦⟨n,x⟩⟧
  map_zero' := (DirectLimit.zero_def (f := S.push) n).symm
  map_add' x y := (DirectLimit.add_def (f := S.push) n x y).symm

theorem injective (n) : Function.Injective (S.inc n) :=
  DirectLimit.mk_injective S.push S.push_inj n

theorem inc_push {i j} (h : i ≤ j) (x : S.Obj i) :
    S.inc j (S.push i j h x) = S.inc i x :=
  DirectLimit.mk_apply (f := S.push) i j x h

theorem inc_step (n) (x : S.Obj n) : S.inc (n+1) (S.step n x) = S.inc n x := by
  have e := S.inc_push (Nat.le_succ n) x
  rw [S.push_next (le_refl n),S.push_self] at e
  exact e

theorem pair (x y : S.Lim) : ∃ i a b, x = S.inc i a ∧ y = S.inc i b :=
  DirectLimit.exists_eq_mk₂ S.push x y

theorem four (w x y z : S.Lim) :
    ∃ i a b c d, w = S.inc i a ∧ x = S.inc i b ∧ y = S.inc i c ∧ z = S.inc i d := by
  obtain ⟨i,a,b,rfl,rfl⟩ := S.pair w x
  obtain ⟨j,c,d,rfl,rfl⟩ := S.pair y z
  exact ⟨max i j,_,_,_,_,(S.inc_push (le_max_left i j) a).symm,
    (S.inc_push (le_max_left i j) b).symm,(S.inc_push (le_max_right i j) c).symm,
    (S.inc_push (le_max_right i j) d).symm⟩

theorem conical (x y : S.Lim) (e : x+y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨i,a,b,rfl,rfl⟩ := S.pair x y
  rw [← map_add,← map_zero (S.inc i)] at e
  obtain ⟨ha,hb⟩ := (S.C i).conical _ _ (S.injective i e)
  simp [ha,hb]

end Chain
end Paper2.Ambient
