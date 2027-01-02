/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic

/-! # Finite priorities for the fourth column

Give each site a vector of scores. Ticket `i` reads coordinate `i` at
its own center. Even after the sites have been colored with repetitions,
the resulting vector is uniform. Lexicographic tie breaking costs at most
a factor of two in the probability of any specified winner.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Fourth

abbrev Scores (n : ℕ) := Fin n → Fin n

variable {n k d : ℕ}

/-- Maximize score, breaking ties in favor of the larger index. -/
def winner (hn : 0 < n) (p : Scores n) : Fin n :=
  (univ.exists_max_image (fun i => toLex (p i, i)) ⟨⟨0, hn⟩, mem_univ _⟩).choose

private theorem le_winner (hn : 0 < n) (p : Scores n) (i : Fin n) :
    toLex (p i, i) ≤ toLex (p (winner hn p), winner hn p) :=
  (univ.exists_max_image (fun a => toLex (p a, a))
    ⟨⟨0, hn⟩, mem_univ _⟩).choose_spec.2 i (mem_univ _)

private theorem le_score (hn : 0 < n) (p : Scores n) (i : Fin n) :
    p i ≤ p (winner hn p) :=
  (Prod.Lex.toLex_le_toLex'.mp (le_winner hn p i)).1

/-- If the two winning tickets have unchanged scores, the winners coincide. -/
theorem winner_eq (hn : 0 < n) {p q : Scores n}
    (hp : p (winner hn p) = q (winner hn p))
    (hq : p (winner hn q) = q (winner hn q)) :
    winner hn p = winner hn q := by
  have h := le_winner hn q (winner hn p)
  rw [← hp, ← hq] at h
  exact congrArg Prod.snd (toLex.injective (le_antisymm h (le_winner hn p (winner hn q))))

/-- Winners below the top score can be raised by one to become strict
winners. Swapping with an arbitrary ticket then encodes that ticket in
the new winning position, with the whole operation reversible. -/
private theorem below_bound (hn : 0 < n) (i : Fin n) :
    n * (univ.filter fun p : Scores n =>
      winner hn p = i ∧ (p i).val + 1 < n).card ≤ Fintype.card (Scores n) := by
  let L := univ.filter fun p : Scores n => winner hn p = i ∧ (p i).val + 1 < n
  have spec (p : ↥L) : winner hn p.val = i ∧ (p.val i).val + 1 < n :=
    (mem_filter.mp p.property).2
  let bump (p : ↥L) : Scores n :=
    Function.update p.val i ⟨(p.val i).val + 1, (spec p).2⟩
  have inj : Function.Injective bump := by
    intro p q h
    apply Subtype.ext
    funext a
    by_cases ha : a = i
    · subst a
      have e := congrArg Fin.val (congrFun h i)
      simp only [bump, Function.update_self, Nat.add_right_cancel_iff] at e
      exact Fin.ext e
    · simpa only [bump, Function.update_of_ne ha] using congrFun h a
  let encode (t : Fin n × ↥L) : Scores n := fun a => bump t.2 (Equiv.swap i t.1 a)
  have decode (j : Fin n) (p : ↥L) : winner hn (encode (j, p)) = j := by
    let w := winner hn (encode (j, p))
    change w = j
    by_contra hne
    have hsw : Equiv.swap i j w ≠ i := by
      simpa only [Equiv.swap_apply_right] using (Equiv.swap i j).injective.ne hne
    have h := le_score hn (encode (j, p)) j
    change bump p (Equiv.swap i j j) ≤ bump p (Equiv.swap i j w) at h
    rw [Equiv.swap_apply_right] at h
    simp only [bump, Function.update_self, Function.update_of_ne hsw] at h
    have hle := le_score hn p.val (Equiv.swap i j w)
    rw [(spec p).1] at hle
    exact (Nat.not_succ_le_self _) (h.trans hle)
  have hi : Function.Injective encode := by
    rintro ⟨j, p⟩ ⟨l, q⟩ h
    have hj : j = l := (decode j p).symm.trans
      ((congrArg (winner hn) h).trans (decode l q))
    subst l
    refine Prod.ext rfl (inj ?_)
    funext a
    simpa only [encode, Equiv.swap_apply_self] using congrFun h (Equiv.swap i j a)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, L] using
    Fintype.card_le_of_injective encode hi

/-- A fixed coordinate is at the top on at most a `1/n` fraction of vectors. -/
private theorem top_bound (i : Fin n) :
    n * (univ.filter fun p : Scores n => (p i).val + 1 = n).card ≤
      Fintype.card (Scores n) := by
  let H := univ.filter fun p : Scores n => (p i).val + 1 = n
  have spec (p : ↥H) : (p.val i).val + 1 = n := (mem_filter.mp p.property).2
  let encode (t : Fin n × ↥H) : Scores n := Function.update t.2.val i t.1
  have hi : Function.Injective encode := by
    rintro ⟨j, p⟩ ⟨l, q⟩ h
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simpa only [encode, Function.update_self] using congrFun h i
    · funext a
      by_cases ha : a = i
      · subst a
        exact Fin.ext (Nat.add_right_cancel ((spec p).trans (spec q).symm))
      · simpa only [encode, Function.update_of_ne ha] using congrFun h a
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, H] using
    Fintype.card_le_of_injective encode hi

theorem winner_bound (hn : 0 < n) (i : Fin n) :
    n * (univ.filter fun p : Scores n => winner hn p = i).card ≤
      2 * Fintype.card (Scores n) := by
  have sub : (univ.filter fun p : Scores n => winner hn p = i) ⊆
      (univ.filter fun p : Scores n => winner hn p = i ∧ (p i).val + 1 < n) ∪
      (univ.filter fun p : Scores n => (p i).val + 1 = n) := by
    intro p hp
    rcases lt_or_eq_of_le (show (p i).val + 1 ≤ n from (p i).isLt) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (Nat.mul_le_mul_left n ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.mul_add, two_mul]
  exact Nat.add_le_add (below_bound hn i) (top_bound i)

/-- The score at index `i` is read from coordinate `i` at color `c i`. -/
def scores (e : Fin k ≃ Scores n) (c : Fin n → Fin d) (σ : Fin d → Fin k) : Scores n :=
  fun i => e (σ (c i)) i

/-- Swap the target scores in each coordinate at *all* colors simultaneously.
This exchanges the two fibers even when several tickets use the same color. -/
private theorem equal_fibers (e : Fin k ≃ Scores n) (c : Fin n → Fin d) (p q : Scores n) :
    (univ.filter fun σ => scores e c σ = p).card =
      (univ.filter fun σ => scores e c σ = q).card := by
  let flip (σ : Fin d → Fin k) (a : Fin d) :=
    e.symm (fun i => Equiv.swap (p i) (q i) (e (σ a) i))
  have inv : Function.Involutive flip := by
    intro σ
    funext a
    simp [flip]
  apply card_equiv inv.toPerm
  intro σ
  simp only [mem_filter, mem_univ, true_and]
  change scores e c σ = p ↔ scores e c (flip σ) = q
  have key (i : Fin n) : scores e c (flip σ) i =
      Equiv.swap (p i) (q i) (scores e c σ i) := by
    simp only [scores, flip, Equiv.apply_symm_apply]
  constructor
  · intro h
    funext i
    rw [key, h, Equiv.swap_apply_left]
  · intro h
    funext i
    apply (Equiv.swap (p i) (q i)).injective
    rw [← key, h, Equiv.swap_apply_left]

private theorem uniform (e : Fin k ≃ Scores n) (c : Fin n → Fin d) :
    ∃ m : ℕ, Fintype.card (Fin d → Fin k) = Fintype.card (Scores n) * m ∧
      ∀ U : Finset (Scores n), (univ.filter fun σ => scores e c σ ∈ U).card = U.card * m := by
  let m := (univ.filter fun σ => scores e c σ = id).card
  have count (U : Finset (Scores n)) :
      (univ.filter fun σ => scores e c σ ∈ U).card = U.card * m := by
    rw [← sum_card_fiberwise_eq_card_filter univ U (scores e c)]
    exact sum_const_nat fun p _ => equal_fibers e c p id
  refine ⟨m, ?_, count⟩
  simpa only [mem_univ, filter_true, card_univ] using count univ

/-- A small set of unwanted winners stays unlikely under arbitrary coloring. -/
theorem avoid_bound (hn : 0 < n) (e : Fin k ≃ Scores n) (c : Fin n → Fin d)
    (A : Finset (Fin n)) (r : ℕ) (hA : r * 2 * A.card ≤ n) :
    r * (univ.filter fun σ => winner hn (scores e c σ) ∈ A).card ≤
      Fintype.card (Fin d → Fin k) := by
  let U := univ.filter fun p : Scores n => winner hn p ∈ A
  have bound : n * U.card ≤ A.card * (2 * Fintype.card (Scores n)) := by
    unfold U
    rw [← sum_card_fiberwise_eq_card_filter univ A (winner hn), mul_sum]
    refine (sum_le_sum fun i _ => winner_bound hn i).trans ?_
    simp
  have small : r * U.card ≤ Fintype.card (Scores n) := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_left_comm]
    refine (Nat.mul_le_mul_left r bound).trans ?_
    rw [Nat.mul_left_comm A.card, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hA
  obtain ⟨m, htotal, hcount⟩ := uniform e c
  have hU : (univ.filter fun σ => winner hn (scores e c σ) ∈ A).card = U.card * m := by
    simpa only [U, mem_filter, mem_univ, true_and] using hcount U
  rw [hU, htotal, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ small

end Weiss.Fourth
