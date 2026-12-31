import LampQueries.Costs

/-! # Corollary 2. Tail estimates charge every finite expectation bound -/
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LampQueries.Random

variable {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : ℝ} {n : ℕ} {P : Ω → Strategy α} {p : X → α}

omit [IsProbabilityMeasure μ] in
theorem pay {A : Set (Ω × X)} {f : Ω × X → ℝ≥0∞} {r : ℝ} (pos : 0 ≤ r)
    (m : MeasurableSet A) (mass : 1/1024 < (μ.prod ν).real A)
    (price : ∀ z ∈ A, ENNReal.ofReal r ≤ f z)
    (budget : (∫⁻ z, f z ∂μ.prod ν) ≤ ENNReal.ofReal b) (pb : 0 ≤ b) :
    r ≤ 1024*b := by
  have h : (∫⁻ z, A.indicator (fun _ => ENNReal.ofReal r) z ∂μ.prod ν) ≤ ENNReal.ofReal b := by
    refine le_trans (lintegral_mono ?_) budget
    intro z
    by_cases e : z ∈ A
    · rw [Set.indicator_of_mem e]
      exact price z e
    simp [e]
  rw [lintegral_indicator m,setLIntegral_const] at h
  have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal pos,ENNReal.toReal_ofReal pb] at a
  unfold Measure.real at mass
  linarith [mul_le_mul_of_nonneg_left mass.le pos]

variable [Countable α] [MeasurableSpace α]

theorem radius_bill (large : 4 ≤ n) (target : Hard n p) (m : Chooses P)
    (err : approximates μ p P) (pb : 0 ≤ b)
    (budget : (∫⁻ z, R P z ∂μ.prod ν) ≤ ENNReal.ofReal b) :
    radius n ≤ 1024*b := by
  have r : 0 ≤ radius n := by
    have a : (4:ℝ) ≤ n := by exact_mod_cast large
    unfold radius
    have l : 0 ≤ (n:ℝ)-1 := by linarith
    positivity
  have h := (target.lower large μ P err).1
  refine pay r (measurable_leaves m _) h ?_ budget pb
  intro z hz
  have e : {x | (wordLength x:ℝ) < radius n} = inner ⌈radius n⌉₊ := by
    ext x
    change (wordLength x : ℝ) < radius n ↔ wordLength x < ⌈radius n⌉₊
    exact Nat.lt_ceil.symm
  rw [e] at hz
  refine le_iSup_of_le ⌈radius n⌉₊ ?_
  rw [Set.indicator_of_mem hz,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)

theorem query_bill (large : 4 ≤ n) (target : Hard n p) (m : Chooses P)
    (err : approximates μ p P) (pb : 0 ≤ b)
    (budget : (∫⁻ z, Q P z ∂μ.prod ν) ≤ ENNReal.ofReal b) :
    ((n:ℝ)/2)^((n:ℝ)/2) ≤ 2^18*(↑(⌊1024*b⌋₊+1:ℕ):ℝ)^4 := by
  let q := ⌊1024*b⌋₊+1
  by_contra! h
  have e := (target.lower large μ P err).2.1 q (by unfold q;omega) h
  have c : (q:ℝ) ≤ 1024*b := by
    refine pay (Nat.cast_nonneg q) (measurable_exceeds m q) e ?_ budget pb
    rintro z ⟨k,y,t,lt⟩
    rw [cost_Q t,ENNReal.ofReal_natCast]
    exact_mod_cast lt.le
  rw [show (q:ℝ) = ↑⌊1024*b⌋₊+1 by simp [q]] at c
  exact (Nat.lt_floor_add_one _).not_ge c

end LampQueries.Random
