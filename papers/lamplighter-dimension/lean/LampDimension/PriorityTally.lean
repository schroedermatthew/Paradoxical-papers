import LampDimension.PrioritySymmetry

/-! # §4.2. One priority trial has failure probability at most ε/2 -/

noncomputable section
open scoped Classical
open Finset MeasureTheory
namespace LampDimension.Prio


variable {Y D : Type} {Q : ℕ} {ε : ℝ}

def ties (e : Y → D) (y z : Y) (w : D → Fin Q) := z ≠ y ∧ w (e y) = w (e z)

/-- Either a strict minimum exists, or the array has a repeated priority. -/
theorem dichotomy {O : Finset Y} (op : 0 < O.card) (e : Y → D) (w : D → Fin Q) :
    1 ≤ (∑ y ∈ O, Local.bit (wins O e y w)) +
      ∑ y ∈ O, ∑ z ∈ O, Local.bit (ties e y z w) := by
  obtain ⟨y,hy,miny⟩ := O.exists_min_image (fun z => w (e z)) (card_pos.mp op)
  by_cases h : wins O e y w
  · have m := single_le_sum (s := O) (f := fun z => Local.bit (wins O e z w))
      (fun _ _ => bit_nonneg _) hy
    rw [show Local.bit (wins O e y w) = 1 by simp [Local.bit,h]] at m
    exact m.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => bit_nonneg _))
  · unfold wins at h
    push Not at h
    obtain ⟨z,hz,ne,low⟩ := h
    have d : ties e y z w := ⟨ne,le_antisymm (miny z hz) low⟩
    have m := single_le_sum (s := O) (f := fun t => Local.bit (ties e y t w))
      (fun _ _ => bit_nonneg _) hz
    rw [show Local.bit (ties e y z w) = 1 by simp [Local.bit,d]] at m
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => bit_nonneg _)
    exact m.trans (single_le_sum (f := fun u => ∑ t ∈ O, Local.bit (ties e u t w))
      (fun _ _ => sum_nonneg fun _ _ => bit_nonneg _) hy)

theorem unique {I O : Finset Y} (sub : I ⊆ O) (e : Y → D) (w : D → Fin Q) :
    Local.bit (¬ ∃ y ∈ I, wins O e y w) + ∑ y ∈ I, Local.bit (wins O e y w) = 1 := by
  by_cases h : ∃ y ∈ I, wins O e y w
  · rw [show Local.bit (¬ ∃ y ∈ I, wins O e y w) = 0 by simp [Local.bit,h],zero_add]
    obtain ⟨y,hy,win⟩ := h
    rw [sum_eq_single_of_mem y hy]
    · simp [Local.bit,win]
    · intro z hz ne
      have k : ¬ wins O e z w := fun q => (win z (sub hz) ne).not_ge (q y (sub hy) ne.symm).le
      simp [Local.bit,k]
  · have k : ∀ y ∈ I, ¬ wins O e y w := fun y hy w => h ⟨y,hy,w⟩
    rw [sum_eq_zero (fun y hy => by simp [Local.bit,k y hy])]
    simp [Local.bit,h]

variable [Fintype D]

theorem ties_total {O : Finset Y} {e : Y → D} (inj : Set.InjOn e ↑O) :
    (∑ y ∈ O, ∑ z ∈ O, tally (ties (Q := Q) e y z)) * Q ≤
      (O.card:ℝ)^2 * Fintype.card (D → Fin Q) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ _ ∈ O, ∑ _ ∈ O, (Fintype.card (D → Fin Q) : ℝ) := by
      refine sum_le_sum fun y hy => ?_
      rw [sum_mul]
      refine sum_le_sum fun z hz => ?_
      by_cases a : z = y
      · simp [a,ties,tally,Local.bit]
      · have eq : ties (Q := Q) e y z = fun w => w (e y) = w (e z) := by
          funext w
          simp [ties,a]
        rw [eq]
        exact tie_bound (Q := Q) (e y) (e z) (fun k => a (inj hz hy k.symm))
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

theorem miss_tally [NeZero Q] {I O : Finset Y} {e : Y → D}
    (sub : I ⊆ O) (inj : Set.InjOn e ↑O) (op : 0 < O.card)
    (top : ε ≤ 1/2) (near : (1-ε/4)*(O.card:ℝ) ≤ I.card)
    (big : 4*(O.card:ℝ)^2 ≤ ε*Q) :
    tally (fun w : D → Fin Q => ¬ ∃ y ∈ I, wins O e y w) ≤
      ε/2 * Fintype.card (D → Fin Q) := by
  obtain ⟨x,hx⟩ := card_pos.mp op
  have dich := sum_le_sum (s := univ) fun w _ => dichotomy (Q := Q) op e w
  rw [sum_add_distrib,sum_comm,sum_comm (s := univ) (t := O),sum_const,card_univ,
    nsmul_eq_mul,mul_one] at dich
  have rev : (∑ y ∈ O, ∑ w : D → Fin Q, ∑ z ∈ O, Local.bit (ties e y z w)) =
      ∑ y ∈ O, ∑ z ∈ O, tally (ties (Q := Q) e y z) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [rev] at dich
  have qp : 0 < (Q:ℝ) := by exact_mod_cast NeZero.pos Q
  have t : (∑ y ∈ O, ∑ z ∈ O, tally (ties (Q := Q) e y z)) ≤
      ε/4 * Fintype.card (D → Fin Q) := by
    apply le_of_mul_le_mul_right _ qp
    apply (ties_total inj).trans
    linarith [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) (Fintype.card (D → Fin Q)))]
  have a := symmetric Q inj (show O ⊆ O from Subset.rfl) hx
  have b := symmetric Q inj sub hx
  have un := sum_congr (s₁ := univ) rfl (fun w _ => unique (Q := Q) sub e w)
  rw [sum_add_distrib,sum_comm (s := univ) (t := I),sum_const,card_univ,nsmul_eq_mul,mul_one] at un
  have all : (1-ε/4)*Fintype.card (D → Fin Q) ≤
      (O.card:ℝ) * tally (wins (Q := Q) O e x) := by
    rw [← a]
    unfold tally at *
    linarith
  have lo := mul_le_mul_of_nonneg_left all (show 0 ≤ 1-ε/4 by linarith)
  have up := mul_le_mul_of_nonneg_right near (tally_nonneg (wins (Q := Q) O e x))
  have nn := mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) (Fintype.card (D → Fin Q)))
  unfold tally at *
  linarith

end LampDimension.Prio
