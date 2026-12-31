import ExceptionalSets.GaugeCost
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # §4.3. Diameter and residue balls for the p-adic metric -/

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {S U : Set ℤ_[p]}

open MeasureTheory MeasureTheory.Measure

theorem ball_ediam_le (n : ℕ) (x : ℤ_[p]) :
    Metric.ediam (ball n x) ≤ ENNReal.ofReal (radius p n) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro a ha b hb
  have m : a ∈ ball n b := by rw [same_ball hb]; exact ha
  rw [ball_closed,Metric.mem_closedBall] at m
  exact m

/-- At the last precision at which one residue class contains the whole set,
two of its points separate at the next digit. -/
theorem exact_cylinder {N : ℕ} (small : Metric.ediam U ≤ ENNReal.ofReal (radius p N))
    (nt : U.Nontrivial) :
    ∃ n ≥ N, ∃ x, U ⊆ ball n x ∧ ENNReal.ofReal (radius p n) = Metric.ediam U := by
  obtain ⟨x,hx,y,hy,ne⟩ := nt
  have ex : ∃ n, ¬ U ⊆ ball n x := by
    obtain ⟨k,v⟩ := PadicInt.exists_pow_neg_lt p (dist_pos.mpr ne.symm)
    refine ⟨k,fun s => ?_⟩
    have m := s hy
    rw [ball_closed,Metric.mem_closedBall] at m
    exact v.not_ge m
  have hN : U ⊆ ball N x := by
    intro z hz
    have h := (Metric.edist_le_ediam_of_mem hz hx).trans small
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (radius_pos _).le] at h
    rw [ball_closed,Metric.mem_closedBall]
    exact h
  have u : N < Nat.find ex := by
    by_contra! e
    exact Nat.find_spec ex fun _ hw => coarser e (hN hw)
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  have s : U ⊆ ball n x := not_not.mp (Nat.find_min ex (by omega))
  have bad : ¬ U ⊆ ball n.succ x := by rw [← e]; exact Nat.find_spec ex
  rw [Nat.succ_eq_add_one] at bad
  obtain ⟨z,hz,k⟩ := Set.not_subset.mp bad
  rw [ball_closed,Metric.mem_closedBall,dist_eq_norm_sub,
    PadicInt.norm_le_pow_iff_norm_lt_pow_add_one,
    show -((↑(n+1)):ℤ)+1 = -(n:ℤ) by omega] at k
  refine ⟨n,by omega,x,s,le_antisymm ?_ ((Metric.ediam_mono s).trans (ball_ediam_le n x))⟩
  have low : radius p n ≤ dist z x := by rw [dist_eq_norm_sub]; exact not_lt.mp k
  apply (ENNReal.ofReal_le_ofReal low).trans
  rw [← edist_dist]
  exact Metric.edist_le_ediam_of_mem hz hx

/-- The p^n residue balls have total diameter at most one. -/
theorem ambient_measure [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (S : Set ℤ_[p]) :
    hausdorffMeasure 1 S ≤ 1 := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  let t (n : ℕ) (i : ZMod (p^n)) := ball n (i.val : ℤ_[p])
  have c (n : ℕ) : S ⊆ ⋃ i, t n i := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨PadicInt.toZModPow n x,?_⟩
    change PadicInt.toZModPow n x = PadicInt.toZModPow n ((PadicInt.toZModPow n x).val : ℤ_[p])
    rw [map_natCast,ZMod.natCast_zmod_val]
  have tend := ENNReal.tendsto_ofReal (radius_zero p)
  rw [ENNReal.ofReal_zero] at tend
  apply (hausdorffMeasure_le_liminf_sum (ι := fun n : ℕ => ZMod (p^n)) 1 S _
    tend t (Eventually.of_forall fun n i => ball_ediam_le n _) (Eventually.of_forall c)).trans
  refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => ?_))
  simp_rw [ENNReal.rpow_one]
  apply (Finset.sum_le_sum (fun i _ => ball_ediam_le n (i.val : ℤ_[p]))).trans
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),Nat.cast_pow,radius,zpow_neg,zpow_natCast,
    mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem ambient_dim (S : Set ℤ_[p]) : dimH S ≤ 1 := by
  borelize ℤ_[p]
  have h : hausdorffMeasure (↑(1:ℝ≥0)) S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using ambient_measure S)
  simpa using dimH_le_of_hausdorffMeasure_ne_top h

end ExceptionalSets
