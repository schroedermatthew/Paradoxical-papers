import ExceptionalSets.Cylinders

/-! # §4.3. Positive measure and full Hausdorff dimension on each patch -/

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {S U : Set ℤ_[p]}

open MeasureTheory MeasureTheory.Measure

/-- Charge a nontrivial member of an arbitrary metric cover to the ball of
the same diameter. A singleton or the empty set needs only the error budget. -/
theorem cover_member {C q : ℝ} (cp : 0 < C) (q0 : 0 < q) {N : ℕ}
    (bound : ∀ n ≥ N, ballCost p C n ≤ (radius p n)^q)
    (small : Metric.ediam U ≤ ENNReal.ofReal (radius p N))
    {ε : ℝ≥0∞} (εpos : 0 < ε) :
    ∃ n x, U ⊆ ball n x ∧ ENNReal.ofReal (ballCost p C n) ≤
      (⨆ _ : U.Nonempty, Metric.ediam U ^ q) + ε := by
  by_cases nt : U.Nontrivial
  · obtain ⟨n,hn,x,hx,e⟩ := exact_cylinder small nt
    refine ⟨n,x,hx,le_add_right (le_iSup_of_le nt.nonempty ?_)⟩
    rw [← e,ENNReal.ofReal_rpow_of_nonneg (radius_pos _).le q0.le]
    exact ENNReal.ofReal_le_ofReal (bound n hn)
  · have t := ENNReal.tendsto_ofReal (cost_tends_zero p cp)
    rw [ENNReal.ofReal_zero] at t
    obtain ⟨n,h⟩ := (t.eventually (gt_mem_nhds εpos)).exists
    have l : ENNReal.ofReal (ballCost p C n) ≤ ε := (show _ < ε from h).le
    rcases U.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · exact ⟨n,0,by rw [e]; exact empty_subset _,le_add_left l⟩
    · refine ⟨n,x,?_,le_add_left l⟩
      intro y hy
      rw [Set.not_nontrivial_iff.mp nt hy hx]
      exact rfl

theorem CountableGauge.positive [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (h : CountableGauge S) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    hausdorffMeasure q S ≠ 0 := by
  obtain ⟨C,c,cp,pos,cost⟩ := h
  obtain ⟨N,b⟩ := eventually_atTop.1 (gauge_le_power p cp q1)
  obtain ⟨ε,posε,hε⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.ofReal_pos.mpr pos).ne' ℕ
  refine ne_of_gt ((tsub_pos_of_lt hε).trans_le ?_)
  rw [hausdorffMeasure_apply]
  refine le_iSup_of_le (ENNReal.ofReal (radius p N))
    (le_iSup_of_le (ENNReal.ofReal_pos.mpr (radius_pos _)) ?_)
  refine le_iInf fun t => le_iInf fun cov => le_iInf fun sm => ?_
  rw [tsub_le_iff_right,← tsum_add]
  choose n x hx hv using fun i => cover_member cp q0 b (sm i) (posε i)
  exact (cost ℕ n x (cov.trans (iUnion_mono hx))).trans (tsum_le_tsum hv)

theorem CountableGauge.dimH (h : CountableGauge S) : _root_.dimH S = 1 := by
  borelize ℤ_[p]
  refine le_antisymm (ambient_dim S) (ENNReal.le_of_forall_pos_nnreal_lt ?_)
  intro q qp qlt
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe] at qlt
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := q) (h.positive qp qlt)

theorem Gauge.dimH (h : Gauge S) (hc : IsCompact S) : _root_.dimH S = 1 :=
  (h.countable hc).dimH

theorem Gauge.patch (h : Gauge S) (hc : IsCompact S) (sub : S ⊆ U) :
    CountableGauge U ∧ _root_.dimH U = 1 := by
  have v := (h.countable hc).mono sub
  exact ⟨v,v.dimH⟩

theorem relatively_open {K : Set ℤ_[p]} (compact : IsCompact K)
    (gauges : ∀ (r : ℕ) (x : ℤ_[p]), (K ∩ ball r x).Nonempty → Gauge (K ∩ ball r x))
    (O : Set ℤ_[p]) (op : IsOpen O) (ne : (K ∩ O).Nonempty) :
    CountableGauge (K ∩ O) ∧ dimH (K ∩ O) = 1 := by
  obtain ⟨x,hx,ho⟩ := ne
  obtain ⟨r,sub⟩ := ball_basis (op.mem_nhds ho)
  exact (gauges r x ⟨x,hx,rfl⟩).patch (compact.inter_right (ball_compact r x).isClosed)
    (inter_subset_inter_right K sub)

/-- The countable deletion in the lamplighter discussion in §1. -/
theorem dimH_remove (h : dimH S = 1) (u : U.Countable) : dimH (S \ U) = 1 := by
  apply le_antisymm (ambient_dim _)
  have b : S ⊆ S \ U ∪ U := by exact fun x hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩
  have d := dimH_mono b
  rw [h,dimH_union,dimH_countable u,max_eq_left zero_le] at d
  exact d

/-- The point obtained by adding p^n realizes the diameter of the ball. -/
theorem ball_ediam (n : ℕ) (x : ℤ_[p]) :
    Metric.ediam (ball n x) = ENNReal.ofReal (radius p n) := by
  have d : dist (x + (p : ℤ_[p]) ^ n) x = radius p n := by
    rw [dist_eq_norm_sub,add_sub_cancel_left,PadicInt.norm_p_pow]; rfl
  have m : x + (p : ℤ_[p]) ^ n ∈ ball n x := by
    rw [ball_closed,Metric.mem_closedBall,d]
    exact le_rfl
  refine le_antisymm (ball_ediam_le n x) ?_
  rw [← d,← edist_dist]
  exact Metric.edist_le_ediam_of_mem m (show x ∈ ball n x from rfl)

/-- Use one common lower bound for the two inequalities of Theorem 1. -/
theorem common_bounds (b : LocalBound S) (g : CountableGauge S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ᶠ s : ℕ in atTop, c*(p:ℝ)^s / s ≤ count s S) ∧ CoverCost S C c := by
  obtain ⟨c,cp,ev⟩ := b
  obtain ⟨C,d,hC,dp,cv⟩ := g
  refine ⟨min c d,C,lt_min cp dp,hC,?_,?_⟩
  · filter_upwards [ev] with s hs
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c d) (by positivity)) (by positivity)).trans hs
  · intro ι _ n x h
    exact (ENNReal.ofReal_le_ofReal (min_le_right c d)).trans (cv ι n x h)

/-- Full conclusion for a relatively open patch from the two covering bounds. -/
theorem patch_bounds (b : LocalBound S) (g : CountableGauge S) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ᶠ s : ℕ in atTop, c*(p:ℝ)^s / s ≤ count s S) ∧ CoverCost S C c) ∧
    Tendsto (box S) atTop (𝓝 1) ∧ dimH S = 1 :=
  ⟨common_bounds b g,box_limit b,g.dimH⟩

#print axioms patch_bounds
#print axioms Gauge.dimH
#print axioms relatively_open
end ExceptionalSets
