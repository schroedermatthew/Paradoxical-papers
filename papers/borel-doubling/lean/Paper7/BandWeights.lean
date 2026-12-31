import Paper7.PortStarBase
import Paper7.BundleMeasureBase

/-! # Paper 7, §12.2. Total length and edge balance of the weighted intervals -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Classical
namespace Paper7.TreeGame.Port

def W (n : ℕ) : List Bool → ℝ
  | [] => 1
  | b::w => W n w * m n b / up n (b::w)

variable {n : ℕ}

theorem up_low (w : List Bool) (b : Bool) : n ≤ up n (b::w) := by
  simp [up]
  split <;> omega

theorem up_high (w : List Bool) : up n w ≤ n+1 := by
  unfold up
  split_ifs <;> omega

theorem m_pos (hn : 2 ≤ n) (b : Bool) : 0 < m n b := by
  unfold m
  split <;> omega

theorem w_pos (hn : 2 ≤ n) (w : List Bool) : 0 < W n w := by
  induction w with
  | nil => simp [W]
  | cons b w ih =>
    have h := m_pos hn b
    have u := lt_of_lt_of_le (by omega : 0 < n) (up_low w b)
    rw [W]
    positivity

theorem link_mass (hn : 2 ≤ n) (w : List Bool) (b : Bool) :
    (up n (b::w):ℝ)*W n (b::w) = (m n b:ℝ)*W n w := by
  have h : 0 < (up n (b::w):ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n) (up_low w b)
  rw [W,mul_div_cancel₀ _ h.ne',mul_comm]

def r (n : ℕ) : ℝ := 1/n + (n-1:ℝ)/(n+1)

theorem children (hn : 2 ≤ n) (w : List Bool) :
    W n (false::w) + W n (true::w) ≤ r n * W n w := by
  unfold r
  rw [add_mul]
  apply add_le_add
  · have hm := link_mass hn w false
    simp [m] at hm
    have le : (n:ℝ) ≤ up n (false::w) := by exact_mod_cast up_low w false
    have h := mul_le_mul_of_nonneg_right le (w_pos hn (false::w)).le
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact h.trans_eq hm
  · have hm := link_mass hn w true
    simp [up,heightLabel,m,Nat.cast_sub (by omega : 1 ≤ n)] at hm
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hm.le

theorem total_of_children (hn : 2 ≤ n) (f : List Bool → ℝ)
    (hf : ∀ w, 0 < f w) (e : f [] = 1)
    (bound_children : ∀ w, f (false :: w) + f (true :: w) ≤ r n * f w) :
    Summable f := by
  have hr : 0 ≤ r n ∧ r n < 1 := contraction hn
  let M := 1 / (1 - r n)
  have eq : 1 + r n * M = M := by
    have a : 0 < 1 - r n := by linarith [hr.2]
    unfold M
    field_simp
    ring
  have mp : 0 < M := one_div_pos.mpr (sub_pos.mpr hr.2)
  have small : 1 ≤ M := by linarith [mul_nonneg hr.1 mp.le]
  have bound (d : ℕ) (S : Finset (List Bool)) (h : ∀ w ∈ S, w.length ≤ d) :
      ∑ w ∈ S, f w ≤ M := by
    induction d generalizing S with
    | zero =>
      have sub : S ⊆ {[]} := fun w hw => Finset.mem_singleton.mpr
        (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h w hw)))
      apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => (hf w).le)).trans
      simpa [e] using small
    | succ d ih =>
      let T := S.image List.tail
      let A := T.image (List.cons false)
      let B := T.image (List.cons true)
      have sub : S ⊆ insert [] (A ∪ B) := by
        intro w hw
        cases w with
        | nil => exact Finset.mem_insert_self _ _
        | cons b w =>
          have h : w ∈ T := Finset.mem_image.mpr ⟨b::w,hw,rfl⟩
          apply Finset.mem_insert_of_mem
          cases b
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      have bd : ∑ w ∈ T, f w ≤ M := ih T (by
        intro w hw
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
        rw [List.length_tail]
        have := h a ha
        omega)
      have dis : Disjoint A B := by
        simp [A,B,Finset.disjoint_left]
      apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => (hf w).le)).trans
      rw [Finset.sum_insert (by simp [A,B]),e,Finset.sum_union dis]
      unfold A B
      have inj (b : Bool) : Function.Injective (List.cons b) := fun _ _ e => (List.cons.inj e).2
      rw [Finset.sum_image (inj _).injOn,Finset.sum_image (inj _).injOn,← Finset.sum_add_distrib]
      have hh := Finset.sum_le_sum (s := T) (fun w _ => bound_children w)
      rw [← Finset.mul_sum] at hh
      exact (add_le_add_right (hh.trans (mul_le_mul_of_nonneg_left bd hr.1)) 1).trans_eq eq
  exact summable_of_sum_le (fun w => (hf w).le)
    (fun S => bound (S.sup List.length) S fun w hw => Finset.le_sup (f := List.length) hw)

theorem total (hn : 2 ≤ n) : Summable (W n) :=
  total_of_children hn (W n) (w_pos hn) rfl (children hn)

abbrev Key (n : ℕ) := List Bool × Offset n
def weight (n : ℕ) (k : Key n) := W n k.1
abbrev Ω (n : ℕ) := Point (Key n) (weight n)

theorem sum_weight (hn : 2 ≤ n) : Summable (weight n) := by
  have h := (total hn).mul_of_nonneg ((hasSum_fintype (fun _ : Offset n => (1:ℝ))).summable)
    (fun w => (w_pos hn w).le) (fun _ => zero_le_one)
  unfold weight
  simpa using h

end Paper7.TreeGame.Port
