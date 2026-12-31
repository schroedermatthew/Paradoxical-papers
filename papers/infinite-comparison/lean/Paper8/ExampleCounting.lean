import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Pow

/-! §11.3. Counting whole lists of lamp choices. For a fixed input,
at most (b-1)^n lists fail it, out of b^n possible lists. -/

open Finset
open scoped Classical
namespace Paper8.Digits

/-- The union of all sets of unsuccessful lists misses at least one list. -/
theorem select {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (hit : C → A → B)
    (bound : Fintype.card C * (Fintype.card B - 1)^Fintype.card A <
      Fintype.card B ^ Fintype.card A) :
    ∃ f : A → B, ∀ c : C, ∃ a : A, f a = hit c a := by
  let bad (c : C) : Finset (A → B) := Fintype.piFinset fun a => univ.erase (hit c a)
  have hc (c) : (bad c).card = (Fintype.card B - 1)^Fintype.card A := by
    simp only [bad,Fintype.card_piFinset,card_erase_of_mem (mem_univ _),card_univ,prod_const]
  by_contra! h
  have cover : (univ : Finset (A → B)) ⊆ univ.biUnion bad := by
    intro f _
    obtain ⟨c,hc'⟩ := h f
    exact mem_biUnion.mpr ⟨c,mem_univ _,Fintype.mem_piFinset.mpr fun a =>
      mem_erase.mpr ⟨hc' a,mem_univ _⟩⟩
  have le := (card_le_card cover).trans card_biUnion_le
  simp only [card_univ,Fintype.card_fun,hc,sum_const,smul_eq_mul] at le
  exact bound.not_ge le

private lemma amplify (b n : ℕ) : (n+1)*b^n ≤ (b+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lo : b^(n+1) ≤ (b+1)^(n+1) := Nat.pow_le_pow_left (Nat.le_succ _) _
    rw [pow_succ (b+1) (n+1),Nat.mul_succ,Nat.succ_mul (n+1)]
    apply Nat.add_le_add _ lo
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

/-- Choose the radix before choosing any of the assignments. -/
theorem radix (a b : ℕ) (hb : 0 < b) :
    ∃ m : ℕ, 1 < m ∧ a * (b-1)^m < b^m := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let n := a*c+1
  refine ⟨n+1,by unfold n; omega,?_⟩
  rw [Nat.succ_sub_one]
  by_cases hc : c = 0
  · simp [hc]
  refine lt_of_lt_of_le ?_ (amplify c n)
  rw [pow_succ', ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by unfold n; omega) (Nat.pow_pos (Nat.pos_of_ne_zero hc))

/-- The n-th move is indexed by its string of digits. -/
def code {m d : ℕ} (t : Fin d → Fin m) := ∑ i, (t i).val * m ^ i.val

lemma code_succ {m d : ℕ} (t : Fin (d+1) → Fin m) :
    code t = (t 0).val + m * code (fun i : Fin d => t i.succ) := by
  rw [code,Fin.sum_univ_succ,code,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact sum_congr rfl fun i _ => by ac_rfl

theorem code_injective {m d : ℕ} (hm : 0 < m) : Function.Injective (@code m d) := by
  induction d with
  | zero => exact fun _ _ _ => funext fun i => i.elim0
  | succ d ih =>
    intro t u e
    rw [code_succ,code_succ] at e
    have e₀ := congrArg (· % m) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t 0).isLt,
      Nat.mod_eq_of_lt (u 0).isLt] at e₀
    rw [e₀] at e
    have he := ih (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext e₀
    | succ k => exact congrFun he k

end Paper8.Digits
