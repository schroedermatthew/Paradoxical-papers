import PadicSeparation.Cost

/-! §4.1. The diameter and Haar probability of the balls in (12). -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal Function
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

def cylinder (d : ℕ) (x : ℤ_[p]) := {y | (d:ℕ∞) ≤ ν (y-x)}

theorem cyl_iff {d : ℕ} {x y : ℤ_[p]} :
    y ∈ cylinder d x ↔ PadicInt.toZModPow d y = PadicInt.toZModPow d x := by
  simp [cylinder,digits,map_sub,sub_eq_zero]

theorem cyl_dist {d : ℕ} {x y : ℤ_[p]} :
    y ∈ cylinder d x ↔ dist y x ≤ ((p:ℝ)^d)⁻¹ := by
  rw [dist_eq_norm_sub,← zpow_natCast,← zpow_neg,PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]
  exact le_ν _ _

theorem cyl_diam (d : ℕ) (x : ℤ_[p]) :
    ediam (cylinder d x) ≤ ENNReal.ofReal (((p:ℝ)^d)⁻¹) := by
  refine ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (cyl_dist.mp (cyl_iff.mpr
    ((cyl_iff.mp hy).trans (cyl_iff.mp hz).symm)))

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

theorem cyl_measure (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (d : ℕ) (x : ℤ_[p]) : μ (cylinder d x) = ENNReal.ofReal (((p:ℝ)^d)⁻¹) := by
  let π := PadicInt.toZModPow (p := p) d
  let y (i : ZMod (p^d)) : ℤ_[p] := i.val
  have yi (i) : π (y i) = i := by simp [π,y]
  have eq (z : ℤ_[p]) : μ (cylinder d z) = μ (cylinder d x) := by
    rw [← measure_preimage_add_right μ (x-z) (cylinder d x)]
    congr 1
    ext a
    simp [cyl_iff,map_add,sub_eq_add_neg,add_left_comm]
    rw [← sub_eq_add_neg,sub_eq_zero]
  have all : (⋃ i, cylinder d (y i)) = univ := by
    exact eq_univ_of_forall fun z => mem_iUnion.mpr ⟨π z,cyl_iff.mpr (yi _).symm⟩
  have dis : Pairwise (Disjoint on fun i => cylinder d (y i)) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun z hi hj => ne ((yi i).symm.trans
      (((cyl_iff.mp hi).symm.trans (cyl_iff.mp hj)).trans (yi j)))
  have meas (i) : MeasurableSet (cylinder d (y i)) := by
    rw [show cylinder d (y i) = closedBall (y i) (((p:ℝ)^d)⁻¹) by
      ext z; exact cyl_dist]
    exact isClosed_closedBall.measurableSet
  have h := measure_iUnion (μ := μ) dis meas
  rw [all,measure_univ,tsum_fintype] at h
  simp_rw [show ∀ i, μ (cylinder d (y i)) = μ (cylinder d x) from fun i => eq (y i),Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [← ENNReal.ofReal_natCast (p^d)] at h
  simp only [Nat.cast_pow] at h
  rw [mul_comm] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h.symm

end PadicSeparation
