import LampDimension.FiniteAvoid
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-! # §2. One block with independent labels, including zero current probabilities -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical
noncomputable section
namespace LampDimension.Local

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ}

def violation (μ : Measure Ω) (N : ℕ) (f : Ω → ℝ) : Set Ω :=
  {x | 4*N*(∫ y, f y ∂μ) < f x}

theorem markov (pos : 0 < N) {f : Ω → ℝ} (hf : Integrable f μ) (nn : 0 ≤ f) :
    μ.real (violation μ N f) ≤ 1/(4*N) := by
  let u := ∫ y, f y ∂μ
  have pn : 0 < (N:ℝ) := by exact_mod_cast pos
  have h : 0 ≤ u := integral_nonneg nn
  rcases h.eq_or_lt with e|e
  · have a := (integral_eq_zero_iff_of_nonneg nn hf).mp e.symm
    have z : μ (violation μ N f) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [a] with x hx
      change ¬ 4*N*u < f x
      simp [← e,hx]
    rw [measureReal_def,z,ENNReal.toReal_zero]
    positivity
  have m := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall nn) hf (4*N*u)
  apply le_trans (b := μ.real {x | 4*N*u ≤ f x})
  · exact measureReal_mono fun x hx => (show 4*N*u < f x from hx).le
  apply le_of_mul_le_mul_left _ (show 0 < 4*N*u by positivity)
  exact m.trans (by change u ≤ _; field_simp; linarith)

variable {U L : Type} [MeasurableSpace L] [MeasurableSingletonClass L] [Finite L]
    (S : ι → Finset U) (X : U → Ω → L) (f : ∀ i, (S i → L) → ℝ)

def evaluate (i : ι) (x : Ω) := f i fun u => X u.val x

def neighbors [Fintype ι] (i : ι) := univ.filter fun j => ¬Disjoint (S i) (S j)

theorem block [Fintype ι] (pos : 0 < N) (size : ∀ i, (neighbors S i).card ≤ N)
    (ind : iIndepFun X μ) (mx : ∀ u, Measurable (X u)) (nn : ∀ i, 0 ≤ f i) :
    ∃ x : Ω, ∀ i, evaluate S X f i x ≤ 4*N*(∫ y, evaluate S X f i y ∂μ) := by
  let A := fun i => violation μ N (evaluate S X f i)
  have small (i : ι) : μ.real (A i) ≤ 1/(4*N) := by
    apply markov (μ := μ) (f := evaluate S X f i) pos _ (fun _ => nn i _)
    have m : Measurable (evaluate S X f i) := (measurable_of_finite (f i)).comp
      (measurable_pi_iff.mpr (fun u : S i => mx u.val))
    have h := (Set.finite_range (fun z => ‖f i z‖)).bddAbove
    obtain ⟨C,hC⟩ := h
    refine (integrable_const (μ := μ) C).mono m.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => le_trans ?_ (Real.le_norm_self C)
    exact hC ⟨fun u => X u.val x,rfl⟩
  have free (i : ι) (T : Finset ι) (_ : i ∉ T) (dis : Disjoint T (neighbors S i)) :
      μ.real (A i ∩ safe A T) = μ.real (A i) * μ.real (safe A T) := by
    let R := T.biUnion S
    have apart : Disjoint (S i) R := by
      refine Finset.disjoint_left.mpr fun u hu hv => ?_
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
      exact Finset.disjoint_left.mp dis hj (mem_filter.mpr ⟨mem_univ _,
        fun b => Finset.disjoint_left.mp b hu h⟩)
    let E := {z : S i → L | 4*N*(∫ y, evaluate S X f i y ∂μ) < f i z}
    let B := {z : R → L | ∀ j, ∀ hj : j ∈ T,
      ¬ 4*N*(∫ y, evaluate S X f j y ∂μ) <
        f j (fun u => z ⟨u.val,mem_biUnion.mpr ⟨j,hj,u.property⟩⟩)}
    have h := (ind.indepFun_finset (S i) R apart mx).measure_inter_preimage_eq_mul E B
      (Set.Finite.measurableSet (Set.toFinite E)) (Set.Finite.measurableSet (Set.toFinite B))
    simp only [measureReal_def]
    exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul
  have good := finite_lemma μ A (neighbors S) pos size small free univ
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp (show safe A univ ≠ ∅ by
    intro e
    simp [e] at good)
  exact ⟨x,fun i => le_of_not_gt (hx i (mem_univ i))⟩

end LampDimension.Local
