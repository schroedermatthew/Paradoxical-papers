import LampQueries.Phase

/-! # §2. Lemma 3 for a cyclic reading -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

variable {m n : ℕ} {δ : ℝ} {p b : X → Fin m}

def Cyclic (p : X → Fin m) (δ : ℝ) := Measurable p ∧
  ν.real {x | (p (act t x)).val ≠ ((p x).val+1)%m} ≤ δ ∧
  ν.real {x | p (act a x) ≠ p x} ≤ δ

theorem rotated_mean {f : X → ℂ} (mf : Measurable f) (hf : ∀ x, ‖f x‖ = 1)
    (hm : 2 ≤ m) (h : Defect f t (root m) δ) : ‖mean f‖ ≤ 2*δ := by
  have v := means (mf.comp (preserves t).measurable)
    ((measurable_const (a := root m)).mul mf) (fun x => hf (act t x))
    (fun x => by simp [root_norm,hf]) h
  change ‖mean (fun x => f (act t x)) - mean (fun x => root m*f x)‖ ≤ _ at v
  rw [mean_move mf,show mean (fun x => root m*f x) = root m * mean f from
    integral_const_mul _ _,← one_sub_mul,norm_mul] at v
  exact (le_mul_of_one_le_left (norm_nonneg _) (root_sep hm)).trans v

theorem lemma3_cyclic (hm : 2 ≤ m) (h : Cyclic p δ) (pos : 0 < δ)
    (hn : n = ⌊1/(2048*δ)⌋₊) (large : 4 ≤ n) (mb : Measurable b)
    (err : ν.real {x | b x ≠ p x} ≤ η) : Precise (phase ∘ b) n δ := by
  have le := scaled pos hn
  have nl : (4:ℝ) ≤ n := by exact_mod_cast large
  have sm : δ ≤ 1/8192 := by linarith [mul_le_mul_of_nonneg_right nl pos.le]
  have ht : Defect (phase ∘ p) t (root m) δ := by
    refine (measureReal_mono ?_).trans h.2.1
    exact fun x hx e => hx (increment hm _ _ e)
  have ha : Defect (phase ∘ p) a 1 δ := by
    refine (measureReal_mono ?_).trans h.2.2
    exact fun x hx e => hx (by simp [e])
  have a : ν.real {x | (phase ∘ b) x ≠ (phase ∘ p) x} ≤ η := by
    refine (measureReal_mono ?_).trans err
    exact fun x hx e => hx (by simp [e])
  have mf := (measurable_of_finite (phase (m := m))).comp mb
  have unit : ∀ x, ‖(phase ∘ b) x‖ = 1 := fun x => unit_phase _
  refine ⟨mf,unit,?_,?_⟩
  · have u := rotated_mean mf unit hm (ht.approx a)
    unfold η at u
    have e : ‖mean (phase ∘ b)‖ ≤ 1/10 := by linarith
    unfold variance
    nlinarith [norm_nonneg (mean (phase ∘ b))]
  intro j hj r hr
  have nz : root m ≠ 0 := norm_pos_iff.mp (by rw [root_norm]; norm_num)
  refine (square_defect mf unit ((ht.lamp ha nz j r).approx a)).trans ?_
  have sj : (j:ℝ) ≤ n := by exact_mod_cast hj.le
  have sr : (r:ℝ) ≤ n := by exact_mod_cast hr.le
  unfold η
  linarith [mul_le_mul_of_nonneg_right sj pos.le,mul_le_mul_of_nonneg_right sr pos.le,
    mul_nonneg (Nat.cast_nonneg n) pos.le]

end LampQueries
