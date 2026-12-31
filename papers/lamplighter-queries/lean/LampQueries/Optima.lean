import LampQueries.ReadAll
import LampQueries.Payment

/-! # Corollary 2. Feasible upper bounds, separately for the two objectives -/
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace LampQueries.Asymptotic
open Random

inductive Model
  | random
  | fixed

inductive Metric
  | radius
  | count

variable {α : Type} {Ω : Type} [MeasurableSpace Ω]

def Budget (model : Model) (metric : Metric) (μ : Measure Ω) (P : Ω → Strategy α)
    (b : ℝ) : Prop :=
  match model, metric with
  | .random,.radius => (∫⁻ z, R P z ∂μ.prod ν) ≤ ENNReal.ofReal b
  | .random,.count => (∫⁻ z, Q P z ∂μ.prod ν) ≤ ENNReal.ofReal b
  | .fixed,.radius => ∃ F : Finset W, (μ.prod ν) (leaves P F) = 0 ∧
      ∀ i ∈ F, (wordLength i:ℝ) ≤ b
  | .fixed,.count => ∃ F : Finset W, (μ.prod ν) (leaves P F) = 0 ∧ (F.card:ℝ) ≤ b

/-- Real upper bounds for the indicated cost. An algorithm with infinite
expected query count can still compete on radius, and conversely. -/
def feasible (task : (X → α) → Prop) (model : Model) (metric : Metric) :=
  {b : ℝ | 0 ≤ b ∧ ∃ (p : X → α), task p ∧
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (μ : Measure Ω₀) (_ : IsProbabilityMeasure μ)
      (P : Ω₀ → Strategy α), Valid μ p P ∧ Budget model metric μ P b}

def optimum (task : (X → α) → Prop) (model : Model) (metric : Metric) :=
  sInf (feasible task model metric)

variable {task : (X → α) → Prop} {F : Finset W} {p : X → α} {b : ℝ}

theorem realizes (m : Model) (ok : task p) (locality : Reads F p) (pos : 0 ≤ b)
    (le : ∀ i ∈ F, (wordLength i:ℝ) ≤ b) :
    b ∈ feasible task m .radius ∧ (F.card:ℝ) ∈ feasible task m .count := by
  have e : ((Measure.dirac ()).prod ν) (leaves (allBits F p) F) = 0 := by
    rw [all_fixed locality,measure_empty]
  constructor
  · refine ⟨pos,p,ok,Unit,inferInstance,Measure.dirac (),inferInstance,allBits F p,
      all_valid locality,?_⟩
    cases m with
    | random => exact all_r locality le
    | fixed => exact ⟨F,e,le⟩
  refine ⟨Nat.cast_nonneg _,p,ok,Unit,inferInstance,Measure.dirac (),inferInstance,
    allBits F p,all_valid locality,?_⟩
  cases m with
  | random => exact all_q locality
  | fixed => exact ⟨F,e,le_rfl⟩

theorem optimal {m : Model} {t : Metric} (feas : b ∈ feasible task m t) :
    0 ≤ optimum task m t ∧ optimum task m t ≤ b := by
  exact ⟨le_csInf ⟨b,feas⟩ (fun _ x => x.1),csInf_le ⟨0,fun _ x => x.1⟩ feas⟩

end LampQueries.Asymptotic
