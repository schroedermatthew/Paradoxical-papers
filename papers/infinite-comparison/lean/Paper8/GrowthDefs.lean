import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Positivity

/-! Section 4.2. Word balls include the identity and both directions of
every generator. The degree bound counts the original generating set,
before symmetrization. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8

variable {G Q : Type} [Group G] [Group Q]

def wordBall (S : Finset G) (n : ℕ) : Finset G := (insert 1 (S ∪ S⁻¹)) ^ n

def PolyKernel (π : G →* Q) (b : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (S : Finset G), S.card ≤ r → (∀ s ∈ S, π s = 1) →
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → (wordBall S n).card ≤ C * n ^ b r

namespace wordBall

variable {S : Finset G} {x y : G} {m n : ℕ}

lemma one (S : Finset G) (n : ℕ) : 1 ∈ wordBall S n := one_mem_pow (mem_insert_self _ _)

lemma pos (S : Finset G) (n : ℕ) : 0 < (wordBall S n).card := card_pos.mpr ⟨1,one S n⟩

lemma mono (h : m ≤ n) : wordBall S m ⊆ wordBall S n :=
  pow_subset_pow_right (mem_insert_self _ _) h

lemma generator (hx : x ∈ S) : x ∈ wordBall S 1 := by
  rw [wordBall,pow_one]
  exact mem_insert_of_mem (mem_union_left _ hx)

lemma power (hx : x ∈ S) (n : ℕ) : x^n ∈ wordBall S n :=
  pow_mem_pow (mem_insert_of_mem (mem_union_left _ hx))

lemma mul (hx : x ∈ wordBall S m) (hy : y ∈ wordBall S n) :
    x*y ∈ wordBall S (m+n) := by
  rw [wordBall,pow_add]
  exact mem_mul.mpr ⟨_,hx,_,hy,rfl⟩

lemma inv (hx : x ∈ wordBall S n) : x⁻¹ ∈ wordBall S n := by
  unfold wordBall at *
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,mem_one] at hx ⊢
    rw [hx,inv_one]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨z,hz,a,ha,rfl⟩ := mem_mul.mp hx
    rw [mul_inv_rev,pow_succ']
    refine mem_mul.mpr ⟨a⁻¹,?_,z⁻¹,ih hz,rfl⟩
    rcases mem_insert.mp ha with rfl|ha
    · simp
    apply mem_insert_of_mem
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_right _ (mem_inv.mpr ⟨a,ha,rfl⟩)
    · obtain ⟨u,hu,rfl⟩ := mem_inv.mp ha
      rw [inv_inv]
      exact mem_union_left _ hu

lemma kernel (π : G →* Q) (hs : ∀ s ∈ S, π s = 1) (hx : x ∈ wordBall S n) : π x = 1 := by
  unfold wordBall at hx
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,mem_one] at hx
    rw [hx,map_one]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨z,hz,a,ha,rfl⟩ := mem_mul.mp hx
    rw [map_mul,ih hz,one_mul]
    rcases mem_insert.mp ha with rfl|ha
    · exact map_one _
    rcases mem_union.mp ha with ha|ha
    · exact hs a ha
    · obtain ⟨u,hu,rfl⟩ := mem_inv.mp ha
      rw [map_inv,hs u hu,inv_one]

end wordBall

/-- Some radius at or above L satisfies the required fourfold estimate.
The bound and the radius can depend on the generating set. -/
theorem PolyKernel.radius {π : G →* Q} {b : ℕ → ℕ} (hg : PolyKernel π b)
    {r : ℕ} {S : Finset G} (hS : S.card ≤ r) (hs : ∀ s ∈ S, π s = 1)
    {L : ℕ} (hl : 0 < L) : ∃ l ≥ L,
    (wordBall S (4*l)).card ≤ 4^(b r+1) * (wordBall S l).card := by
  obtain ⟨C,hC⟩ := hg r S hS hs
  by_contra! bad
  have lower (i : ℕ) : 4^i * (4^i)^(b r) ≤ (wordBall S (4^i*L)).card := by
    induction i with
    | zero => simpa using wordBall.pos S L
    | succ i ih =>
      have hle : L ≤ 4^i*L := Nat.le_mul_of_pos_left _ (by positivity)
      calc
        _ = 4^(b r+1) * (4^i * (4^i)^(b r)) := by
          rw [pow_succ 4 i,pow_succ 4 (b r),mul_pow]
          ac_rfl
        _ ≤ 4^(b r+1) * (wordBall S (4^i*L)).card := Nat.mul_le_mul_left _ ih
        _ ≤ (wordBall S (4^(i+1)*L)).card := by
          rw [pow_succ' 4 i,mul_assoc]
          exact (bad _ hle).le
  let i := C * L^(b r)
  have upper := (lower i).trans (hC _ (by positivity))
  have h : 4^i * (4^i)^(b r) ≤ i * (4^i)^(b r) := by
    refine upper.trans_eq ?_
    rw [mul_pow]
    unfold i
    ac_rfl
  exact (Nat.lt_pow_self (by decide : 1 < 4)).not_ge
    (Nat.le_of_mul_le_mul_right h (by positivity))

end Paper8
