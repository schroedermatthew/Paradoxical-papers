import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Section 5. The coefficients encoding the integer delays. -/

open Filter Topology
noncomputable section
namespace InvariantSampling

variable {X : Type} (u : ℕ → X → ℕ)

def coeff (j : ℕ) (x : X) : ℝ :=
  ⨆ n : ℕ, if j < u n x then 1 / ((n : ℝ) + 1) else 0

lemma coeff_measurable [MeasurableSpace X] (hu : ∀ n, Measurable (u n)) (j : ℕ) :
    Measurable (coeff u j) :=
  Measurable.iSup fun n => Measurable.ite (measurableSet_lt measurable_const (hu n))
    measurable_const measurable_const

private lemma candidate_le (j : ℕ) (x : X) (n : ℕ) :
    (if j < u n x then 1 / ((n : ℝ) + 1) else 0) ≤ 1 := by
  split
  · exact div_le_self zero_le_one (by simp)
  · exact zero_le_one

lemma coeff_range (j : ℕ) (x : X) : coeff u j x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Real.iSup_nonneg fun n => ?_, ciSup_le (candidate_le u j x)⟩
  split <;> positivity

lemma coeff_ge {j n : ℕ} {x : X} (h : j < u n x) :
    1 / ((n : ℝ) + 1) ≤ coeff u j x := by
  have ha := le_ciSup (f := fun m : ℕ => if j < u m x then 1 / ((m : ℝ) + 1) else 0)
    ⟨1, Set.forall_mem_range.mpr (candidate_le u j x)⟩ n
  simp only [h, ↓reduceIte] at ha
  exact ha

lemma coeff_tendsto (x : X) : Tendsto (fun j => coeff u j x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun j =>
    ha.trans_le (coeff_range u j x).1), fun b hb => ?_⟩
  have hp : (0 : ℝ) < b / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hp)
  filter_upwards [eventually_ge_atTop ((Finset.range N).sup fun n => u n x)] with j hj
  refine lt_of_le_of_lt (b := b / 2) (ciSup_le fun n => ?_) (by linarith)
  split
  · next h =>
      exact hN n (le_of_not_gt fun hn => h.not_ge
        ((Finset.le_sup (f := fun m => u m x) (Finset.mem_range.mpr hn)).trans hj))
  · exact hp.le

end InvariantSampling
