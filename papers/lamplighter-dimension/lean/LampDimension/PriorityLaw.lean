import LampDimension.Priority

/-! # §4.2. Reorganizing independent copies as one label per site -/

noncomputable section
open scoped Classical
open Finset MeasureTheory
namespace LampDimension.Prio


variable {A L Ω : Type} {M H Q : ℕ}

/-- The measure of a finite event is the sum of the probabilities of its atoms. -/
theorem finite_event [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Prop) :
    μ.real {w | P w} = ∑ w, if P w then μ.real {w} else 0 := by
  have m : MeasurableSet {w | P w} := (Set.toFinite _).measurableSet
  have i : Integrable ({w | P w}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator m
  rw [← integral_indicator_one m,integral_fintype i]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : P w <;> simp [Set.indicator,h]

variable [Fintype A] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L]

omit [Nonempty L] in
theorem uniform_site (w : A → L) :
    (Measure.pi (fun _ : A => ProbabilityTheory.uniformOn (Set.univ : Set L))).real {w} =
      (Fintype.card (A → L):ℝ)⁻¹ := by
  rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod,Fintype.card_fun,
    Nat.cast_pow,← inv_pow]
  simp only [ProbabilityTheory.uniformOn_univ,Measure.count_singleton,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,one_div,prod_const,card_univ]

theorem rearrange [Fintype Ω] (e : (Fin M → Ω) ≃ (A → L)) (B : (A → L) → Prop) :
    (Measure.pi (fun _ : A => ProbabilityTheory.uniformOn (Set.univ : Set L))).real {w | B w} =
      ∑ f : Fin M → Ω, if B (e f) then ∏ _ : Fin M, (Fintype.card Ω:ℝ)⁻¹ else 0 := by
  rw [finite_event,← Equiv.sum_comp e]
  simp only [uniform_site,← Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,← inv_pow,prod_const,card_univ]

/-- Unpack a label array according to the copy and ticket indices. -/
def pack (A : Type) (M H Q : ℕ) :
    (Fin M → A × Fin H → Fin Q) ≃ (A → Prio M H Q) where
  toFun f x i h := f i (x,h)
  invFun g i z := g z.1 i z.2
  left_inv _ := rfl
  right_inv _ := rfl

end LampDimension.Prio
