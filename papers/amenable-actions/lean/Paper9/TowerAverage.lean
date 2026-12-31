import Paper9.TowerCompare
import Paper9.SweepCapture

/-! §7.2. Lemma 19 under (B), for any continuous real function.
The finite-valued and norm bounds are unnecessary on a compact
space. Start the schedule with the prescribed old tower and pass
to a limit of uniform class probabilities if smoothing fails. -/

open Set MeasureTheory Filter Topology ProbabilityTheory
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [Countable G] [MulAction G X]
    [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    {R T : X → X → Prop}

omit [TotallyDisconnectedSpace X] in
lemma class_average (t : AFTower T) (x : X) (f : C(X,ℝ)) :
    (∫ y, f y ∂(sample t x : Measure X)) =
      (∑ y ∈ (fin t x).toFinset, f y) / (fiber T x).ncard := by
  let F := (fin t x).toFinset
  have eq : (F : Set X) = fiber T x := (fin t x).coe_toFinset
  have fF : IntegrableOn f (↑F : Set X) Measure.count := by
    let : IsFiniteMeasure (Measure.count.restrict (↑F : Set X)) :=
      ⟨by rw [Measure.restrict_apply_univ,Measure.count_apply_finite _ F.finite_toSet]
          exact ENNReal.natCast_lt_top _⟩
    exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have q := setIntegral_finset _ fF
  rw [eq] at q
  change (∫ y, f y ∂uniformOn _) = _
  rw [uniformOn,ProbabilityTheory.cond,integral_smul_measure,Measure.count_apply_finite _ (fin t x),
    q,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_inv_mul]
  simp [F,measureReal_def,ncard_eq_toFinset_card _ (fin t x)]

variable [Nonempty X] [PerfectSpace X]

theorem lemma19 (am : Amenable G) (hm : MulAction.IsMinimal G X) (b : Boundary G X)
    (hr : GTower G R) (f : C(X, ℝ))
    (zero : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      (∫ y, f y ∂μ) = 0) {ε : ℝ} (p : 0 < ε) :
    ∃ T : X → X → Prop, ∃ t : GTower G T, R ≤ T ∧
      ∀ x, |(∑ y ∈ (fin t.tower x).toFinset, f y) / (fiber T x).ncard| < ε := by
  have cap := lemma17 am b
  obtain ⟨D,hD⟩ := schedule_from hr cap (smoothing am hm cap)
  have inc (n) : R ≤ D.T n := hD ▸ D.mono (Nat.zero_le n)
  by_contra! no
  choose x bad using fun i => no _ (D.good i) (inc i)
  let z (i) := sample (D.good i).tower (x i)
  obtain ⟨ν,u,hu,lim⟩ := CompactSpace.tendsto_subseq z
  have inv := D.measures_down (μ := (ν : Measure X)) inferInstance
    (limit_invariant D.exhaustion D.eqv hu.tendsto_atTop (x ∘ u) lim)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim
    (BoundedContinuousFunction.mkOfCompact f)).abs
  have y : |(∫ w, f w ∂(ν : Measure X))| < ε := by rw [zero _ inferInstance inv,abs_zero]; exact p
  obtain ⟨i,hi⟩ := (h.eventually_lt_const y).exists
  change |(∫ w, f w ∂(sample (D.good (u i)).tower (x (u i)) : Measure X))| < ε at hi
  rw [class_average] at hi
  exact hi.not_ge (bad _)

end Paper9.Tower
