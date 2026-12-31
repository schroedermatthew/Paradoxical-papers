import FiniteSeries.Record
import Mathlib.Tactic.Linarith

/-! # §2.2. Two successive reductions remove a binary exponential -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

/-- The ordinary binary tower, with an arbitrary seed. -/
def tower (s : ℕ) : ℕ → ℕ
  | 0 => s
  | n+1 => 2^tower s n

def F (b : ℕ) : ℕ := 2^2^(100*b^2)

theorem base_le (s n : ℕ) : s + n ≤ tower s n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [tower]
    have t : tower s n < 2^tower s n := Nat.lt_two_pow_self
    omega

theorem seed_le {s t : ℕ} (h : s ≤ t) (n : ℕ) : tower s n ≤ tower t n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [tower,tower]
    exact Nat.pow_le_pow_right (by decide) ih

theorem quadratic {v : ℕ} (h : 10 ≤ v) : v*v ≤ 2^v := by
  induction v,h using Nat.le_induction with
  | base => decide
  | succ v h ih =>
    rw [pow_succ]
    nlinarith

theorem first_step {b v : ℕ} (p : 0 < b) (h : 100*b^2 ≤ v) :
    (2*(2*(2^v)*b))^b ≤ 2^(2^v) := by
  have hb : b ≤ v := by nlinarith
  have tv : 10 ≤ v := by nlinarith
  have q : 2*(2*(2^v)*b) ≤ 2^(1+1+v+v) := by
    rw [pow_add,pow_add,pow_add,pow_one]
    have l : b ≤ 2^v := hb.trans (Nat.lt_two_pow_self.le)
    nlinarith [Nat.mul_le_mul_left (2^v) l]
  apply (Nat.pow_le_pow_left q b).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (quadratic tv)
  have hh : 3*b ≤ v := by nlinarith
  nlinarith [Nat.mul_le_mul_left v hh]

theorem second_step (b u : ℕ) (hu : 1 ≤ u) :
    (2*(2^u))^b ≤ 2^(2*u*b) := by
  rw [← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))

theorem absorb {t y k z : ℕ} (p : 100 ≤ z) (ht : t ≤ z) (hy : y ≤ z)
    (hk : k ≤ z) (r : ℕ) (hr : r ≤ t*(y+1)*k+1) :
    100*r^2 ≤ 2^(2^z) := by
  have a : z ≤ 2^z := Nat.lt_two_pow_self.le
  have b : z+1 ≤ 2^z := Nat.lt_two_pow_self
  have s : t*(y+1)*k ≤ 2^(z+z+z) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (ht.trans a) ((Nat.succ_le_succ hy).trans b))
      (hk.trans a)
  have h : r ≤ 2^(z+z+z+1) := by
    rw [pow_succ]
    have : 0 < 2^(z+z+z) := pow_pos (by decide) _
    omega
  have q := Nat.mul_le_mul (show 100 ≤ 2^7 by decide) (Nat.pow_le_pow_left h 2)
  rw [← pow_mul,← pow_add] at q
  apply q.trans
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (quadratic (v := z) (by omega))
  nlinarith

theorem absorb_tower {t y k r n b : ℕ} (p : 100 ≤ n) (ht : t ≤ n)
    (hy : y ≤ tower 1 n) (hk : k ≤ n) (hb : 0 < b)
    (hr : r ≤ t*(y+1)*k+1) : F r ≤ tower (100*b^2) (n+2+2) := by
  have z : n ≤ tower 1 n := by have := base_le 1 n;omega
  apply le_trans _ (seed_le (show 1 ≤ 100*b^2 by nlinarith) (n+2+2))
  have q := absorb (p.trans z) (ht.trans z) hy (hk.trans z) r hr
  unfold F
  rw [tower,tower,tower,tower]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) q)

/-- The stated two steps suffice at each height above F. -/
theorem descend [MeasurableConstSMul G X] {Ω : (X → ℕ) → Prop} (reg : Preserved G Ω)
    (W T : Finset G) (inc : T ⊆ W)
    (J : ℕ → Subgroup G) (sub : Monotone J) (step : ∀ i, Descent (J i) (J (i+1)) W)
    (H : Subgroup G) (n : ℕ) (c : X → ℕ) (old : Detect Ω (J (2*n)) H T c)
    (bound : ∀ x, c x < tower (100*(W.card+1)^2) (n+2)) :
    ∃ z : X → ℕ, Detect Ω (J 0) H T z ∧ ∀ x, z x < F (W.card+1) := by
  induction n generalizing c with
  | zero => exact ⟨c,old,bound⟩
  | succ n ih =>
    let b := W.card+1
    let v := tower (100*b^2) n
    let u := 2^v
    have p : 0 < b := Nat.succ_pos _
    have h : 100*b^2 ≤ v := le_trans (Nat.le_add_right _ _) (base_le _ n)
    have pu : 0 < u := pow_pos (by decide) _
    have a : ∀ x, c x < 2^(2^u) := bound
    rw [show 2*(n+1) = 2*n+1+1 by omega] at old
    obtain ⟨y,d,e⟩ := reduce reg old (sub (Nat.le_succ _)) (step _) inc (pow_pos (by decide) _) a
    have q (x) : y x < 2^(2*u*b) :=
      (e x).trans_le ((Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)).trans
        (second_step b u pu))
    obtain ⟨z,l,s⟩ := reduce reg d (sub (Nat.le_succ _)) (step _) inc (by positivity) q
    apply ih z l
    intro x
    exact (s x).trans_le ((Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)).trans
      (first_step p h))

end Paint
end FiniteSeries
