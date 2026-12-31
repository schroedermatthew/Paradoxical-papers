import LampDimension.Intervals

/-! # §§6.1–6.2. Counting clock-position pairs and the equality case -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension

def number {ι : Type} [Fintype ι] (g : ι → Prop) : ℝ :=
  ↑(univ.filter g).card

theorem number_sum {ι : Type} [Fintype ι] (g : ι → Prop) :
    number g = ∑ i, if g i then (1 : ℝ) else 0 := by
  rw [number,← sum_filter]
  simp

theorem number_mono {ι : Type} [Fintype ι] {g h : ι → Prop} (e : ∀ i, g i → h i) :
    number g ≤ number h := by
  unfold number
  exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun i _ => e i))

variable {ι : Type} [Fintype ι] {s P : ℕ} {ε : ℝ} {f : ι → ℤ → ℤ}

structure LineList (s P : ℕ) (ε : ℝ) (f : ι → ℤ → ℤ) : Prop where
  bound : ∀ i, InRange P (f i)
  majority : ∀ x : ℤ, (1-ε)*Fintype.card ι ≤ number (fun i => Good s (f i) x)

theorem slots_sum (s P : ℕ) (g : ℤ → ℤ) (x : ℤ) :
    ((slots s P g x).card : ℝ) =
      ∑ k ∈ range P, if Good s g (x+k) then (1 : ℝ) else 0 := by
  rw [slots,← sum_filter]
  simp

namespace LineList
variable (h : LineList s P ε f)
include h

theorem count (x : ℤ) :
    (1-ε)*Fintype.card ι*P ≤ ∑ i, ((slots s P (f i) x).card : ℝ) := by
  simp_rw [slots_sum]
  rw [sum_comm]
  have m := sum_le_sum (s := range P) (fun k _ => h.majority (x+k))
  simp only [sum_const,card_range,nsmul_eq_mul,number_sum] at m
  rw [mul_comm]
  exact m

theorem room [Nonempty ι] (e : ε < 1) : 2*s < P := by
  have pos : 0 < number (fun i => Good s (f i) 0) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr e) (by exact_mod_cast Fintype.card_pos)) (h.majority _)
  unfold number at pos
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have a := Good.safe (mem_filter.mp hi).2 (h.bound i)
  rw [safe,mem_Ico] at a
  omega

theorem necessary [Nonempty ι] (e : ε < 1) : 2*(s : ℝ) ≤ ε*P := by
  have ht := h.room e
  have b := (h.count 0).trans (sum_le_sum fun i _ =>
    Nat.cast_le (α := ℝ) |>.mpr (interval_count (h.bound i) 0 s))
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_sub ht.le,Nat.cast_mul,Nat.cast_ofNat] at b
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card ι : ℝ) by exact_mod_cast Fintype.card_pos)
  linarith

theorem exact_count [Nonempty ι] (e : ε < 1) (eq : ε*P = 2*(s : ℝ)) (x : ℤ) (i : ι) :
    (slots s P (f i) x).card = P - 2*s := by
  have ht := h.room e
  have b (j : ι) := interval_count (h.bound j) x s
  by_contra ne
  have lt : (∑ j, ((slots s P (f j) x).card : ℝ)) < ∑ _j : ι, ((P - 2*s : ℕ) : ℝ) :=
    sum_lt_sum (fun j _ => Nat.cast_le.mpr (b j))
      ⟨i,mem_univ _,Nat.cast_lt.mpr (lt_of_le_of_ne (b i) ne)⟩
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_sub ht.le,Nat.cast_mul,Nat.cast_ofNat] at lt
  linarith [h.count x,congrArg (fun y => (Fintype.card ι : ℝ)*y) eq]

/-- Every single clock has a periodic good set at equality. -/
theorem periodic [Nonempty ι] (e : ε < 1) (eq : ε*P = 2*(s : ℝ)) (x : ℤ) (i : ι) :
    Good s (f i) (x+P) ↔ Good s (f i) x := by
  let g (k : ℕ) := if Good s (f i) (x+k) then (1 : ℝ) else 0
  have a := (slots_sum s P (f i) x).symm.trans (congrArg Nat.cast (h.exact_count e eq x i))
  have b := (slots_sum s P (f i) (x+1)).symm.trans
    (congrArg Nat.cast (h.exact_count e eq (x+1) i))
  have c : ∑ k ∈ range P, g k = ∑ k ∈ range P, g (k+1) := by
    simpa [g,add_assoc,add_comm,add_left_comm] using a.trans b.symm
  have d := (sum_range_succ g P).symm.trans (sum_range_succ' g P)
  rw [c] at d
  have d' := add_left_cancel d
  simp only [g,Nat.cast_zero,add_zero] at d'
  by_cases l : Good s (f i) (x+P) <;> by_cases r : Good s (f i) x <;> simp_all

end LineList
end LampDimension
