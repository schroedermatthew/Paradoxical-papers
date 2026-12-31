import LampQueries.Output
import LampQueries.Threshold

/-! # §2. Lemma 3 for a rank and for prediction of its selected bit -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

def sign (A : Set X) (x : X) : ℂ := if x ∈ A then 1 else -1

theorem unit_sign (A : Set X) (x : X) : ‖sign A x‖ = 1 := by
  unfold sign
  split <;> simp

theorem meas_sign {A : Set X} (m : MeasurableSet A) : Measurable (sign A) :=
  Measurable.ite m measurable_const measurable_const

theorem sign_mean {A : Set X} (m : MeasurableSet A) :
    ‖mean (sign A)‖ = |2*ν.real A - 1| := by
  have e : sign A = fun x => A.indicator (fun _ => (2:ℂ)) x - 1 := by
    funext x
    by_cases p : x ∈ A <;> simp [p,sign]
    norm_num
  rw [e,mean,integral_sub ((integrable_const _).indicator m) (integrable_const _),
    integral_indicator m,setIntegral_const,integral_const,probReal_univ,one_smul,
    Complex.real_smul]
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rw [mul_comm]

variable {u : X → ℤ} {δ : ℝ} {k : ℤ} {n : ℕ}

theorem crossing (m : Measurable u) (k : ℤ) {g : W}
    (h : ν.real {x | u (act g x) ≤ u x} ≤ δ) :
    Defect (sign (upper u k)) g 1 (2*δ) := by
  let A := upper u k
  let B := act g ⁻¹' A
  have ma : MeasurableSet A := m measurableSet_Ioi
  have mb : MeasurableSet B := (preserves g).measurable ma
  have a : ν.real (A \ B) ≤ δ := by
    refine (measureReal_mono ?_).trans h
    intro x hx
    have lo : k < u x := hx.1
    have hi : ¬ k < u (act g x) := hx.2
    exact le_trans (le_of_not_gt hi) lo.le
  have b : ν.real (B \ A) ≤ δ := by
    have e : ν.real B = ν.real A := pull g ma
    have c := measureReal_inter_add_sdiff (μ := ν) (s := A) mb
    have d := measureReal_inter_add_sdiff (μ := ν) (s := B) ma
    rw [Set.inter_comm] at d
    linarith
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add a b))
  intro x hx
  change sign A (act g x) ≠ 1*sign A x at hx
  by_cases c : x ∈ A <;> by_cases d : act g x ∈ A
  · exact (hx (by simp [sign,c,d])).elim
  · exact Or.inl ⟨c,d⟩
  · exact Or.inr ⟨d,c⟩
  exact (hx (by simp [sign,c,d])).elim

theorem rank_test (h : Rank u δ) (pos : 0 < δ) (hn : n = ⌊1/(2048*δ)⌋₊)
    (large : 4 ≤ n) (balanced : |ν.real (upper u k)-1/2| ≤ δ/2)
    {B : Set X} (mb : MeasurableSet B)
    (err : ν.real {x | sign B x ≠ sign (upper u k) x} ≤ η) : Precise (sign B) n δ := by
  have le := scaled pos hn
  have nl : (4:ℝ) ≤ n := by exact_mod_cast large
  have sm : δ ≤ 1/8192 := by linarith [mul_le_mul_of_nonneg_right nl pos.le]
  refine ⟨meas_sign mb,unit_sign B,?_,?_⟩
  · have v := means (meas_sign mb) (meas_sign (show MeasurableSet (upper u k)
      from h.1 measurableSet_Ioi)) (unit_sign B) (unit_sign _) err
    have a := norm_sub_norm_le (mean (sign B)) (mean (sign (upper u k)))
    rw [sign_mean (show MeasurableSet (upper u k) from h.1 measurableSet_Ioi)] at a
    have u' : |2*ν.real (upper u k) - 1| ≤ δ := by
      rw [abs_le] at balanced ⊢
      constructor <;> linarith
    unfold η at v
    have t : ‖mean (sign B)‖ ≤ 1/10 := by linarith
    unfold variance
    nlinarith [norm_nonneg (mean (sign B))]
  intro j hj r hr
  have ht := crossing h.1 k h.2.1
  have ha := (ht.inv one_ne_zero).mul (crossing h.1 k h.2.2)
  rw [inv_mul_cancel_left,inv_one,one_mul] at ha
  have a := (ht.lamp ha one_ne_zero j r).approx err
  refine (square_defect (meas_sign mb) (unit_sign B) a).trans ?_
  have sj : (j:ℝ) ≤ n := by exact_mod_cast hj.le
  have sr : (r:ℝ) ≤ n := by exact_mod_cast hr.le
  unfold η
  linarith [mul_le_mul_of_nonneg_right sj pos.le,mul_le_mul_of_nonneg_right sr pos.le]

theorem lemma3_rank (h : Rank u δ) (pos : 0 < δ) (hn : n = ⌊1/(2048*δ)⌋₊)
    (large : 4 ≤ n) :
    ∃ k, |ν.real (upper u k)-1/2| ≤ δ/2 ∧
      (∀ B, MeasurableSet B → ν.real {x | ¬ (x ∈ B ↔ x ∈ upper u k)} ≤ η →
        Precise (sign B) n δ) ∧
      ∀ b : X → ℤ, Measurable b → ν.real {x | b x ≠ u x} ≤ η →
        Precise (sign (upper b k)) n δ := by
  obtain ⟨k,hk⟩ := rank_threshold h
  refine ⟨k,hk,?_,?_⟩
  · intro B mb e
    apply rank_test h pos hn large hk mb
    refine (measureReal_mono ?_).trans e
    intro x hx p
    exact hx (by simp [sign,p])
  intro b m e
  apply rank_test h pos hn large hk (show MeasurableSet (upper b k) from m measurableSet_Ioi)
  refine (measureReal_mono ?_).trans e
  intro x hx p
  exact hx (by by_cases a : k < u x <;> simp [sign,upper,p,a])

end LampQueries
