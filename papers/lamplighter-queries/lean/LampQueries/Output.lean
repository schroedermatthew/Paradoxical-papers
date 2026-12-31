import LampQueries.Defect
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # §2. The variance and squared error tests for a unit observation -/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace LampQueries

def η : ℝ := 5/1024

def mean (f : X → ℂ) := ∫ x, f x ∂ν
def variance (f : X → ℂ) := 1 - ‖mean f‖^2
def square (f : X → ℂ) := ∫ x, ‖f x‖^2 ∂ν

structure Test (f : X → ℂ) (n : ℕ) : Prop where
  meas : Measurable f
  unit : ∀ x, ‖f x‖ = 1
  large : 0.99 ≤ variance f
  close : ∀ j : ℕ, j < n → ∀ r : ℕ, r < n →
    square (fun x => f (act (lampMove j r) x) - f x) ≤ 7/128

variable {f u : X → ℂ} {g : W} {z : ℂ} {d : ℝ}

theorem mean_move (mf : Measurable f) (g : W) :
    mean (fun x => f (act g x)) = mean f := by
  unfold mean
  exact (integral_map (preserves g).measurable.aemeasurable mf.aestronglyMeasurable).symm.trans
    (by rw [(preserves g).map_eq])

theorem unit_int (mf : Measurable f) (hf : ∀ x, ‖f x‖ = 1) : Integrable f ν := by
  apply (integrable_const (μ := ν) (1:ℝ)).mono mf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [hf]

theorem error_integral {A : Set X} (m : MeasurableSet A) (h : ν.real A ≤ d)
    {F : X → ℝ} (intF : Integrable F ν) {K : ℝ} (pk : 0 ≤ K)
    (upper : ∀ x, F x ≤ K) (vanish : ∀ x ∉ A, F x = 0) :
    (∫ x, F x ∂ν) ≤ K*d := by
  apply le_trans (b := ∫ x, A.indicator (fun _ => K) x ∂ν)
  · apply integral_mono intF ((integrable_const K).indicator m)
    intro x
    by_cases a : x ∈ A
    · simpa only [Set.indicator_of_mem a] using upper x
    rw [Set.indicator_of_notMem a,vanish x a]
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h pk

theorem means (mf : Measurable f) (mu : Measurable u) (hf : ∀ x, ‖f x‖ = 1)
    (hu : ∀ x, ‖u x‖ = 1) (e : ν.real {x | f x ≠ u x} ≤ d) :
    ‖mean f - mean u‖ ≤ 2*d := by
  have b := unit_int mf hf
  have c := unit_int mu hu
  unfold mean
  rw [← integral_sub b c]
  apply (norm_integral_le_integral_norm _).trans
  apply error_integral (measurableSet_eq_fun mf mu).compl e (b.sub c).norm (by norm_num)
  · exact fun x => (norm_sub_le _ _).trans (by simp [hf,hu];norm_num)
  · intro x hx
    have p : f x = u x := not_not.mp hx
    simp [p]

theorem square_defect (mf : Measurable f) (hf : ∀ x, ‖f x‖ = 1)
    (e : Defect f g 1 d) :
    square (fun x => f (act g x) - f x) ≤ 4*d := by
  simp only [Defect,one_mul] at e
  have m := mf.comp (preserves g).measurable
  have upper (x : X) : ‖f (act g x) - f x‖^2 ≤ 4 := by
    have b : ‖f (act g x) - f x‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [hf];norm_num)
    nlinarith [norm_nonneg (f (act g x) - f x)]
  refine error_integral (measurableSet_eq_fun m mf).compl e ?_ (by norm_num) upper ?_
  · apply (integrable_const (μ := ν) (4:ℝ)).mono'
      (((m.sub mf).norm.pow_const 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using upper x
  intro x hx
  have p : f (act g x) = f x := not_not.mp hx
  simp [p]

theorem scaled {n : ℕ} {δ : ℝ} (pos : 0 < δ)
    (hn : n = ⌊1/(2048*δ)⌋₊) : n*δ ≤ 1/2048 := by
  rw [hn]
  have h := Nat.floor_le (show (0:ℝ) ≤ 1/(2048*δ) by positivity)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- The full estimate of Lemma 3 before substituting the scale. -/
structure Precise (f : X → ℂ) (n : ℕ) (δ : ℝ) : Prop where
  meas : Measurable f
  unit : ∀ x, ‖f x‖ = 1
  large : 0.99 ≤ variance f
  close : ∀ j : ℕ, j < n → ∀ r : ℕ, r < n →
    square (fun x => f (act (lampMove j r) x) - f x) ≤ 4*(8*n*δ+2*η)

theorem Precise.test {δ : ℝ} {n : ℕ} (h : Precise f n δ)
    (pos : 0 < δ) (hn : n = ⌊1/(2048*δ)⌋₊) : Test f n := by
  refine ⟨h.meas,h.unit,h.large,fun j a r b => (h.close j a r b).trans ?_⟩
  unfold η
  linarith [scaled pos hn]

end LampQueries
