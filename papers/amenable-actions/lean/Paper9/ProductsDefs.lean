import Mathlib.Algebra.Group.Subgroup.Pointwise
import Paper9.ShiftDefs

/-! §5.4, equation (8). Each P j records when two points lie in the same
partition element. Only openness, refinement and invariance are needed. -/

open scoped Pointwise
namespace Paper9

structure ProductData (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] where
  H : ℕ → Subgroup G
  hfin : ∀ j, (H j : Set G).Finite
  mono : Monotone H
  exh : ∀ g : G, ∃ j, g ∈ H j
  P : ℕ → X → X → Prop
  equiv : ∀ j, Equivalence (P j)
  refineP : ∀ {j k}, j ≤ k → ∀ {x y}, P k x y → P j x y
  invariant : ∀ j g, g ∈ H j → ∀ {x y}, P j x y → P j (g • x) (g • y)
  opened : ∀ j x, IsOpen {y | P j x y}

namespace ProductData

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] (D : ProductData G X)

/-- Set stabilizer of the atom of x in the j-th partition. -/
def S (j : ℕ) (x : X) : Subgroup G where
  carrier := {g | g ∈ D.H j ∧ D.P j x (g • x)}
  one_mem' := ⟨(D.H j).one_mem, by rw [one_smul]; exact (D.equiv j).refl x⟩
  mul_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    refine ⟨(D.H j).mul_mem ha hb, ?_⟩
    rw [mul_smul]
    exact (D.equiv j).trans h (D.invariant j _ ha k)
  inv_mem' := by
    rintro a ⟨ha,h⟩
    have hi := (D.H j).inv_mem ha
    refine ⟨hi, ?_⟩
    have e := D.invariant j _ hi h
    rw [inv_smul_smul] at e
    exact (D.equiv j).symm e

theorem mem_S {j : ℕ} {x : X} {g : G} :
    g ∈ D.S j x ↔ g ∈ D.H j ∧ D.P j x (g • x) := Iff.rfl

theorem S_le (j : ℕ) (x : X) : D.S j x ≤ D.H j := fun _ h => h.1

theorem S_congr {j : ℕ} {x y : X} (h : D.P j x y) : D.S j x = D.S j y := by
  have f {a b : X} (e : D.P j a b) : D.S j a ≤ D.S j b := by
    intro g hg
    exact ⟨hg.1, (D.equiv j).trans ((D.equiv j).symm e)
      ((D.equiv j).trans hg.2 (D.invariant j _ hg.1 e))⟩
  exact le_antisymm (f h) (f ((D.equiv j).symm h))

/-- The ordered set product H n · S (n+1) x · ... · S k x. For k ≤ n
we use the initial subgroup. -/
def A (n k : ℕ) (x : X) : Set G :=
  Nat.rec (motive := fun _ => Set G) (D.H n : Set G)
    (fun j acc => if n ≤ j then acc * (D.S (j+1) x : Set G) else D.H n) k

theorem A_self (n : ℕ) (x : X) : D.A n n x = D.H n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if n+1 ≤ n then D.A (n+1) n x * (D.S (n+1) x : Set G) else _) = _
    exact ite_eq_right (Nat.not_succ_le_self n)

theorem A_step {n k : ℕ} (h : n ≤ k) (x : X) :
    D.A n (k+1) x = D.A n k x * (D.S (k+1) x : Set G) := by
  exact ite_eq_left h

/-- Membership in the increasing union of the sets A(n,k,x) • x. -/
def R (n : ℕ) (x y : X) : Prop :=
  ∃ k ≥ n, ∃ a ∈ D.A n k x, a • x = y

end ProductData
end Paper9
