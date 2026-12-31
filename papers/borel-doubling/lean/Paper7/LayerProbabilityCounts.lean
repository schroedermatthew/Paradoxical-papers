import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Paper 7, §14.4. Marginal laws and counting physical inputs

An address gives one cyclic displacement at each of h successive
levels. The n^h addresses are counted with their multiplicities, even
when some return the same rooted type.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Paper7.LayerProbability
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → Ω) {n : ℕ}

/-- Read from the top layer k+h down to level k, using one exponent
for each adjacent pair of levels. -/
def shift (k : ℕ) : (h : ℕ) → (Fin h → Fin n) → Ω → Ω
  | 0, _ => id
  | h+1, a => shift k h (fun i => a i.castSucc) ∘ (f (k+h))^[(a (Fin.last h)).val]

variable (inv : ∀ j, MeasurePreserving (f j) μ μ)
include inv

theorem shift_preserving (k h : ℕ) (a : Fin h → Fin n) :
    MeasurePreserving (shift f k h a) μ μ := by
  induction h with
  | zero => exact MeasurePreserving.id μ
  | succ h ih =>
    exact (ih (fun i => a i.castSucc)).comp ((inv (k+h)).iterate (a (Fin.last h)).val)

/-- One-step marginal identity in the notation of the layer argument. -/
theorem marginal {E : Type} [MeasurableSpace E] (read : ℕ → Ω → E)
    (mr : ∀ j, Measurable (read j)) (j a : ℕ) :
    μ.map (read j ∘ (f j)^[a]) = μ.map (read j) := by
  have h := (inv j).iterate a
  rw [← Measure.map_map (mr j) h.measurable,h.map_eq]

/-- Union bound for all inputs at one fixed depth. -/
theorem failure_bound (k h n : ℕ) {bad : Set Ω} (meas : MeasurableSet bad) :
    μ {x | ∃ a : Fin h → Fin n, shift f k h a x ∈ bad} ≤
      ((n^h : ℕ) : ℝ≥0∞) * μ bad := by
  let E := fun a : Fin h → Fin n => shift f k h a ⁻¹' bad
  have eq : {x | ∃ a : Fin h → Fin n, shift f k h a x ∈ bad} = ⋃ a, E a := by
    ext; simp [E]
  rw [eq]
  apply (measure_iUnion_fintype_le μ E).trans
  have same (a) : μ (E a) = μ bad :=
    (shift_preserving f inv k h a).measure_preimage meas.nullMeasurableSet
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,le_refl]

/-- The counting rule, simultaneously for the n^h inputs for each fixed h. -/
theorem failure_limit (bad : ℕ → Set Ω) (meas : ∀ k, MeasurableSet (bad k))
    (lim : Tendsto (fun k => μ (bad k)) atTop (𝓝 0)) (h n : ℕ) :
    Tendsto (fun k => μ {x | ∃ a : Fin h → Fin n, shift f k h a x ∈ bad k}) atTop (𝓝 0) := by
  have high := ENNReal.Tendsto.const_mul (a := ((n^h : ℕ) : ℝ≥0∞)) lim
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at high
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
    (fun _ => bot_le) (fun k => failure_bound f inv k h n (meas k))

end Paper7.LayerProbability
