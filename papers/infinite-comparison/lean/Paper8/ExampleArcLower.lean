import Paper8.ExampleAvoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith

/-! §10.1. Strict covering bound, including the reciprocal-integer case. -/

open Finset MeasureTheory
noncomputable section
namespace Paper8.Rotate

abbrev Circle := AddCircle (1 : ℝ)

theorem open_arc_obstruction (θ c : Circle) {ℓ : ℝ} (r : ℕ) (hr : (r : ℝ) * ℓ ≤ 1)
    (hl : 0 < ℓ) (F : Finset ℤ) (hF : F.card ≤ r) :
    ∃ z : Circle, ∀ n ∈ F, z + n • θ ∉ Metric.ball c (ℓ/2) := by
  by_contra! cover
  let T := (↥F × {e : ℝ // 0 < e ∧ e < ℓ/2})
  let U (i : T) := Metric.ball (c - i.1.val • θ) i.2.val
  have all : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨n,hn,h⟩ := cover x
    rw [Metric.mem_ball,← dist_sub_right _ _ (n • θ),add_sub_cancel_right] at h
    obtain ⟨e,he,he'⟩ := exists_between h
    exact Set.mem_iUnion.mpr ⟨⟨⟨n,hn⟩,⟨e,dist_nonneg.trans_lt he,he'⟩⟩,he⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) all
  obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ 0))
  obtain ⟨j,_,hj⟩ := s.exists_max_image (fun i => i.2.val) ⟨i,hi⟩
  let B (n : ℤ) := Metric.closedBall (c - n • θ) j.2.val
  have sub : Set.univ ⊆ ⋃ n ∈ F, B n := by
    intro x hx
    obtain ⟨t,ht,hit⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion₂.mpr ⟨t.1,t.1.property,(Metric.mem_ball.mp hit).le.trans (hj t ht)⟩
  have bad := (measure_mono (μ := volume) sub).trans (measure_biUnion_finset_le F B)
  simp only [B,AddCircle.measure_univ,AddCircle.volume_closedBall,sum_const] at bad
  rw [← ENNReal.ofReal_nsmul,nsmul_eq_mul] at bad
  apply (not_lt_of_ge bad)
  rw [ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have fpos : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr ⟨i.1.val,i.1.property⟩
  calc
    _ < (F.card : ℝ) * ℓ := mul_lt_mul_of_pos_left
      ((min_le_right _ _).trans_lt (by linarith [j.2.property.2])) fpos
    _ ≤ (r : ℝ) * ℓ := mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hl.le
    _ ≤ 1 := hr

end Paper8.Rotate
