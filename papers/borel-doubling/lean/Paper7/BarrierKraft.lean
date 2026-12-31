import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! # Paper 7 §13.2. Choosing the words of a finite growth interval

An earlier word of length d forbids at most q^(L-d) words of length L,
as witnessed by the injection reading just the remaining suffix. Assigning
a longest word last makes this count sufficient at every induction step.
-/

open Classical

namespace Paper7.Growth

variable {q : ℕ}

/-- The first d positions of two streams agree. -/
def Agree (d : ℕ) (u v : ℕ → Fin q) := ∀ k < d, u k = v k

/-- A length L word extended beyond the last letter with a fixed symbol. -/
def pad [NeZero q] {L : ℕ} (w : Fin L → Fin q) (i : ℕ) :=
  if h : i < L then w ⟨i,h⟩ else 0

variable [NeZero q]

noncomputable def blocked (L d : ℕ) (u : ℕ → Fin q) :=
  Finset.univ.filter fun w : Fin L → Fin q => Agree d (pad w) u

theorem blocked_bound {L d : ℕ} (h : d ≤ L) (u : ℕ → Fin q) :
    (blocked L d u).card ≤ q^(L-d) := by
  let tail : (Fin L → Fin q) → Fin (L-d) → Fin q :=
    fun w i => w ⟨d+i.val,by omega⟩
  have le : (blocked L d u).card ≤ (Finset.univ : Finset (Fin (L-d) → Fin q)).card := by
    apply Finset.card_le_card_of_injOn tail
    · exact fun _ _ => Finset.mem_univ _
    · intro a ha b hb eq
      funext i
      by_cases hi : i.val < d
      · have h₁ := (Finset.mem_filter.mp ha).2 i.val hi
        have h₂ := (Finset.mem_filter.mp hb).2 i.val hi
        simpa [pad] using h₁.trans h₂.symm
      · have e := congrFun eq (⟨i.val-d,by omega⟩ : Fin (L-d))
        unfold tail at e
        simpa [Nat.add_sub_of_le (le_of_not_gt hi)] using e
  simpa using le

/-- Distinct codewords disagree at a position preceding both lengths.
This formulation also excludes duplicate words with equal lengths. -/
def PrefixCode {ι : Type} (s : Finset ι) (d : ι → ℕ) (w : ι → ℕ → Fin q) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ k, k < d i ∧ k < d j ∧ w i k ≠ w j k

theorem room {ι : Type} (s : Finset ι) (d : ι → ℕ) (L : ℕ) (hs : ∀ i ∈ s, d i ≤ L)
    (w : ι → ℕ → Fin q)
    (hk : (∑ i ∈ s, (1:ℝ)/q^(d i)) < 1) :
    ∃ v : ℕ → Fin q, ∀ i ∈ s, ¬ Agree (d i) v (w i) := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have card : ∑ i ∈ s, q^(L-d i) < q^L := by
    have eq : (∑ i ∈ s, (q:ℝ)^(L-d i)) =
        (∑ i ∈ s, (1:ℝ)/q^(d i)) * q^L := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [div_mul_eq_mul_div,one_mul,eq_div_iff (by positivity),← pow_add,
        Nat.sub_add_cancel (hs i hi)]
    have h : ∑ i ∈ s, (q:ℝ)^(L-d i) < q^L := by
      rw [eq]
      exact mul_lt_of_lt_one_left (by positivity) hk
    exact_mod_cast h
  let U := s.biUnion fun i => blocked L (d i) (w i)
  have size : U.card < (Finset.univ : Finset (Fin L → Fin q)).card := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    have le := Finset.sum_le_sum (fun i hi => blocked_bound (hs i hi) (w i))
    simpa using le.trans_lt card
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  refine ⟨pad v,fun i hi ha => hv ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩

theorem finite_kraft {ι : Type} (s : Finset ι) (d : ι → ℕ)
    (hk : (∑ i ∈ s, (1:ℝ)/q^(d i)) ≤ 1) :
    ∃ w : ι → ℕ → Fin q, PrefixCode s d w := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · exact ⟨fun _ _ => 0,by simp [PrefixCode,h]⟩
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s d h
    have lt : (∑ i ∈ s.erase a, (1:ℝ)/q^(d i)) < 1 := by
      have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      rw [← Finset.sum_erase_add _ _ ha] at hk
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hk
    obtain ⟨w,hw⟩ := ih _ (Finset.erase_ssubset ha) lt.le
    obtain ⟨v,hv⟩ := room (s.erase a) d (d a)
      (fun i hi => hmax i (Finset.mem_of_mem_erase hi)) w lt
    have diff (i) (hi : i ∈ s.erase a) : ∃ k, k < d i ∧ v k ≠ w i k := by
      by_contra! hh
      exact hv i hi hh
    refine ⟨fun i => if i = a then v else w i,?_⟩
    intro i hi j hj ne
    by_cases ei : i = a
    · subst i
      obtain ⟨k,hk,he⟩ := diff j (Finset.mem_erase.mpr ⟨ne.symm,hj⟩)
      exact ⟨k,hk.trans_le (hmax j hj),hk,by simpa [ne.symm] using he⟩
    by_cases ej : j = a
    · subst j
      obtain ⟨k,hk,he⟩ := diff i (Finset.mem_erase.mpr ⟨ne,hi⟩)
      exact ⟨k,hk,hk.trans_le (hmax i hi),by simpa [ne] using he.symm⟩
    simpa [ei,ej] using hw i (Finset.mem_erase.mpr ⟨ei,hi⟩) j
      (Finset.mem_erase.mpr ⟨ej,hj⟩) ne

end Paper7.Growth
