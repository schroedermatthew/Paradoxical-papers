import PadicSeparation.Exceptional

/-! §4.1. Tail covers of a limsup, with no uniformity required in the number
of sets at a scale. The total remaining cost bounds each diameter. -/
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
noncomputable section
namespace PadicSeparation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {I : ℕ → Type*} [∀ k, Countable (I k)]

theorem tail_cover (T : ∀ k, I k → Set X) {s : ℝ} (hs : 0 < s)
    (fin : ∑' k, ∑' i, ediam (T k i) ^ s ≠ ∞) :
    μH[s] (limsup (fun k => ⋃ i, T k i) atTop) = 0 := by
  let t (n : ℕ) (a : Σ k, I (k+n)) := T (a.1+n) a.2
  let f (k : ℕ) : ℝ≥0∞ := ∑' i, ediam (T k i) ^ s
  let C (n : ℕ) : ℝ≥0∞ := ∑' k : ℕ, f (k+n)
  have small := ENNReal.tendsto_sum_nat_add f fin
  have rad : Tendsto (fun n => C n ^ s⁻¹) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := s⁻¹)).continuousAt.tendsto.comp small
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (inv_pos.mpr hs)] using h
  have bd (n : ℕ) (a : Σ k, I (k+n)) : ediam (t n a) ≤ C n ^ s⁻¹ := by
    have le : ediam (t n a)^s ≤ C n := by
      unfold C f
      exact le_trans (le_tsum (fun i => ediam (T (a.1+n) i)^s) a.2)
        (le_tsum (fun k => ∑' i, ediam (T (k+n) i)^s) a.1)
    simpa only [ENNReal.rpow_rpow_inv hs.ne'] using
      ENNReal.rpow_le_rpow le (inv_pos.mpr hs).le
  have sub (n : ℕ) : limsup (fun k => ⋃ i, T k i) atTop ⊆ ⋃ a, t n a := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hx) n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨j,i⟩,hi⟩
  have eq : (fun n => ∑' a, ediam (t n a)^s) = C := by
    funext n
    exact tsum_sigma (β := fun k => I (k+n)) (fun k i => ediam (T (k+n) i)^s)
  have h := Measure.hausdorffMeasure_le_liminf_tsum s _ _ rad t
    (Eventually.of_forall bd) (Eventually.of_forall sub)
  rw [eq,small.liminf_eq] at h
  exact nonpos_iff_eq_zero.mp h

end PadicSeparation
