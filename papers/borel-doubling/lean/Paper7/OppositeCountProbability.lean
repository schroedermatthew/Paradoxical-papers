import Paper7.OppositeCountBlocks

/-! # Paper 7, §15.2. Arbitrarily late full blocks at every height -/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open scoped ENNReal
namespace Paper7.TreeGame
variable {n : ℕ}

namespace Meetings
variable [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t) (P : Propagation p g t d)

def bad (k h : ℕ) : Set Ω := {z | ¬ Full p t h (M.vertex (k+h) z)}

theorem bad_eq (k h : ℕ) :
    M.bad k h = ⋃ i, M.translate k h i ⁻¹' {z | ¬ 0 < M.amount k z} := by
  ext z
  simp only [bad,Full,mem_ofPred_eq,mem_iUnion,mem_preimage,amount,← M.step]
  constructor
  · intro e
    by_contra none
    apply e
    intro y hy
    obtain ⟨i,rfl⟩ := (M.below_iff_translate k h z y).mp hy
    exact not_not.mp (fun h => none ⟨i,h⟩)
  · rintro ⟨i,hi⟩ h
    exact hi (h _ (M.below_ancestor k _ z i))

include P
theorem bad_measurable (k h : ℕ) : MeasurableSet (M.bad k h) := by
  rw [M.bad_eq]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_lt measurable_const (M.measurable_amount P k)).compl.preimage
      (M.translate_preserves k h i).measurable

variable [IsProbabilityMeasure μ]

theorem bad_limit (h : ℕ) : Tendsto (fun k => μ (M.bad k h)) atTop (𝓝 0) := by
  have lim := ENNReal.Tendsto.const_mul (a := ↑(n^h)) (M.failure_limit P)
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) ?_
  intro k
  let A := {z | ¬ 0 < M.amount k z}
  have m : MeasurableSet A := (measurableSet_lt measurable_const (M.measurable_amount P k)).compl
  change μ (M.bad k h) ≤ ↑(n^h) * μ A
  rw [M.bad_eq]
  exact (measure_iUnion_fintype_le μ _).trans (by
    calc
      _ = ∑ _i : Fin (n^h), μ A := Finset.sum_congr rfl fun i _ =>
        (M.translate_preserves k h i).measure_preimage m.nullMeasurableSet
      _ ≤ _ := by simp)

theorem arbitrarily_late :
    ∀ᵐ z ∂μ, ∀ h b : ℕ, ∃ k ≥ b, Full p t h (M.vertex (k+h) z) := by
  rw [ae_all_iff]
  intro h
  rw [ae_all_iff]
  intro b
  rw [ae_iff]
  apply le_antisymm _ bot_le
  exact ge_of_tendsto (M.bad_limit P h) ((eventually_ge_atTop b).mono fun k hk =>
    measure_mono fun z e f => e ⟨k,hk,f⟩)

end Meetings
end Paper7.TreeGame
