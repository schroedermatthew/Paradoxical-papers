import LampSpeed.Source
import Mathlib.Analysis.SpecificLimits.Normed

/-! Finite right Følner sets in additive commutative groups. An image of
a box may identify many exponent vectors. Its cardinality still grows at
most polynomially, hence some consecutive pair has small relative growth. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace LampSpeed.Folner

private theorem small_growth (f : ℕ → ℕ) (d m : ℕ) (hf : 0 < f 0)
    (hb : ∀ n, f n ≤ (n+1)^d) :
    ∃ n, m * f (n+1) ≤ (m+1) * f n := by
  by_cases hm : m = 0
  · exact ⟨0, by simp [hm]⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let r := ((m:ℝ)+1) / m
  have hr : 1 < r := (one_lt_div hm').mpr (by linarith)
  have hr' : 0 < r := lt_trans zero_lt_one hr
  by_contra! h
  have hg (n : ℕ) : r ^ n ≤ (f n : ℝ) := by
    induction n with
    | zero => rw [pow_zero]; exact_mod_cast hf
    | succ n ih =>
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left ih hr'.le).trans ?_
      unfold r
      rw [div_mul_eq_mul_div, div_le_iff₀ hm', mul_comm _ (m:ℝ)]
      exact_mod_cast (h n).le
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt d hr).eventually
    (gt_mem_nhds (show 0 < 1/r by positivity))
  obtain ⟨n,hn,hn'⟩ := (hev.and (eventually_gt_atTop 0)).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  have hu : ((j+1:ℕ):ℝ)^d < r^j := by
    rw [div_lt_iff₀ (by positivity : 0 < r^(j+1)), pow_succ, ← mul_assoc,
      mul_right_comm, one_div, inv_mul_cancel₀ hr'.ne', one_mul] at hn
    exact hn
  exact hu.not_ge ((hg j).trans (by exact_mod_cast hb j))

variable {A : Type} [AddCommGroup A]

private def box (S : Finset A) (n : ℕ) : Finset A :=
  univ.image fun w : S → Fin (n+1) => ∑ t : S, (w t).val • t.val

private theorem box_mono (S : Finset A) (n : ℕ) : box S n ⊆ box S (n+1) := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨fun t => (w t).castSucc, mem_univ _, rfl⟩

private theorem box_shift (S : Finset A) (n : ℕ) (a : A) (ha : a ∈ box S n)
    (b : A) (hb : b ∈ S) : a+b ∈ box S (n+1) := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp ha
  let j : S := ⟨b,hb⟩
  let v (t : S) : Fin (n+1+1) := ⟨(w t).val + (if t = j then 1 else 0), by
    split <;> omega⟩
  refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
  simp only [v, add_smul, sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [j]
  · intro t _ ht; simp [ht]

/-- Both the small box and every prescribed translate are contained
in a single slightly larger box. No finiteness hypothesis on A is needed. -/
theorem additive (S : Finset A) (m : ℕ) :
    ∃ U V : Finset A, U.Nonempty ∧ U ⊆ V ∧
      (∀ a ∈ U, ∀ b ∈ S, a+b ∈ V) ∧ m * V.card ≤ (m+1) * U.card := by
  have pos (n : ℕ) : (box S n).Nonempty :=
    ⟨_, mem_image.mpr ⟨fun _ => 0, mem_univ _, rfl⟩⟩
  have h (n : ℕ) : (box S n).card ≤ (n+1)^S.card := by
    unfold box
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨n,hn⟩ := small_growth _ S.card m (pos 0).card_pos h
  exact ⟨box S n, box S (n+1), pos n, box_mono S n, box_shift S n, hn⟩

end LampSpeed.Folner
