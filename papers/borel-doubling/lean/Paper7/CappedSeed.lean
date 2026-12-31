import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Set.Countable

/-! # Paper 7, §7.6. The capped seed and its algebraic order

We use the algebraic preorder throughout. Neither the target cone nor
its countable submonoid has to be cancellative or partially ordered.
-/

open Function
namespace Paper7.Capped
variable {A M : Type} [AddCommMonoid A] [AddCommMonoid M]

def Below (x y : M) : Prop := ∃ z, x + z = y

def OrderUnit (x : M) : Prop := ∀ y, ∃ r : ℕ, 0 < r ∧ Below y (r • x)

def Simple (M : Type) [AddCommMonoid M] : Prop := ∀ x : M, x ≠ 0 → OrderUnit x

def Conical (M : Type) [AddCommMonoid M] : Prop :=
  ∀ x y : M, x + y = 0 → x = 0 ∧ y = 0

def Halves (M : Type) [AddCommMonoid M] : Prop := ∀ x : M, ∃ y, y + y = x

def Refines (M : Type) [AddCommMonoid M] : Prop :=
  ∀ a b c d : M, a + b = c + d →
    ∃ p q r s, p + q = a ∧ r + s = b ∧ p + r = c ∧ q + s = d

def AlmostUnperforated (M : Type) [AddCommMonoid M] : Prop :=
  ∀ (x y : M) (r : ℕ), 0 < r → Below ((r+1) • x) (r • y) → Below x y

structure Unitary (e : A →+ M) : Prop where
  inj : Injective e
  cofinal : ∀ x : M, ∃ a, Below x (e a)
  witness : ∀ a b z, e a + z = e b → ∃ c, e c = z

theorem Unitary.order {e : A →+ M} (u : Unitary e) (x y : A) :
    Below (e x) (e y) ↔ Below x y := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := u.witness x y z hz
    exact ⟨a,u.inj ((map_add _ _ _).trans hz)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨e z,(map_add _ _ _).symm⟩

structure Seed (n : ℕ) where
  val : ℕ
  le : val ≤ n

namespace Seed
variable {n : ℕ}

@[ext] theorem ext {x y : Seed n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : Finite (Seed n) :=
  Finite.of_injective (fun x : Seed n => (⟨x.val,Nat.lt_succ_of_le x.le⟩ : Fin (n+1)))
    (fun _ _ h => ext (congrArg Fin.val h))

instance : Zero (Seed n) := ⟨⟨0,Nat.zero_le _⟩⟩
instance : Add (Seed n) := ⟨fun x y => ⟨min (x.val + y.val) n,min_le_right _ _⟩⟩

theorem zero_val : (0 : Seed n).val = 0 := rfl
theorem add_val (x y : Seed n) : (x+y).val = min (x.val + y.val) n := rfl

instance : AddCommMonoid (Seed n) where
  add_zero x := ext (by rw [add_val,zero_val,Nat.add_zero,min_eq_left x.le])
  zero_add x := ext (by rw [add_val,zero_val,Nat.zero_add,min_eq_left x.le])
  add_comm x y := ext (by rw [add_val,add_val,Nat.add_comm])
  add_assoc x y z := ext (by simp only [add_val]; omega)
  nsmul := nsmulRec

def cap (n k : ℕ) : Seed n := ⟨min k n,min_le_right _ _⟩

def gen (n : ℕ) : Seed n := cap n 1

theorem nsmul_val (x : Seed n) (r : ℕ) : (r • x).val = min (r * x.val) n := by
  induction r with
  | zero => simp [zero_val]
  | succ r ih => rw [succ_nsmul,add_val,ih,Nat.succ_mul]; omega

theorem multiples (n k : ℕ) : k • gen n = cap n k := by
  apply ext
  rw [nsmul_val]
  change min (k * min 1 n) n = min k n
  cases n with
  | zero => simp
  | succ n => rw [min_eq_left (show 1 ≤ n+1 from Nat.succ_pos n),Nat.mul_one]

theorem generates (x : Seed n) : x.val • gen n = x := by
  rw [multiples]
  exact ext (min_eq_left x.le)

theorem order (x y : Seed n) : Below x y ↔ x.val ≤ y.val := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [add_val]
    exact le_min (Nat.le_add_right _ _) x.le
  · intro h
    refine ⟨⟨y.val - x.val,(Nat.sub_le _ _).trans y.le⟩,ext ?_⟩
    exact (congrArg (fun k => min k n) (Nat.add_sub_of_le h)).trans (min_eq_left y.le)

theorem conical (n : ℕ) : Conical (Seed n) := by
  intro x y e
  have hx := (order x 0).mp ⟨y,e⟩
  have hy := (order y 0).mp ⟨x,(add_comm y x).trans e⟩
  exact ⟨ext (Nat.eq_zero_of_le_zero hx),ext (Nat.eq_zero_of_le_zero hy)⟩

theorem simple (n : ℕ) : Simple (Seed n) := by
  intro x hx y
  have pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun e => hx (ext e)
  have big : n ≤ n * x.val := by simpa using Nat.mul_le_mul_left n pos
  refine ⟨n,pos.trans x.le,(order _ _).mpr ?_⟩
  rw [nsmul_val,min_eq_right big]
  exact y.le

end Seed
end Paper7.Capped