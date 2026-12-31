import Paper9.SweepDefs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrate the count of available samples and collect both ends
of crossing edges. All measures of translated sets use invariance. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable [ContinuousConstSMul G X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

theorem left_over {F : Finset G} (f : F.Nonempty) {P U : Set X}
    (p : IsClopen P) (u : IsClopen U)
    (h : ∀ x ∈ Uᶜ, ((live F P x).card : ℝ) ≤ F.card * η)
    (a : 0 < η) (b : μ.real U < η) : μ.real Pᶜ < 2*η := by
  let V (g : G) := (g • ·) ⁻¹' Pᶜ
  have m (g : G) : MeasurableSet (V g) :=
    (p.compl.preimage (continuous_const_smul g)).2.measurableSet
  let I (g : G) := (V g).indicator (1 : X → ℝ)
  have l (g) : Integrable (I g) μ := (integrable_const 1).indicator (m g)
  have e (g) : (∫ x, I g x ∂μ) = μ.real Pᶜ := by
    rw [show I g = _ from rfl,integral_indicator_one (m g)]
    exact congrArg ENNReal.toReal (SMulInvariantMeasure.measure_preimage_smul g
      p.compl.2.measurableSet)
  have pt (x : X) : ∑ g ∈ F, I g x ≤
      F.card * (η + U.indicator (1 : X → ℝ) x) := by
    have t : (∑ g ∈ F, I g x) = ((live F P x).card : ℝ) := by
      simp only [I,V,Set.indicator,Pi.one_apply,mem_preimage,mem_compl_iff,Finset.sum_boole,live]
    rw [t]
    by_cases k : x ∈ U
    · rw [indicator_of_mem k,Pi.one_apply]
      exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    simpa [k] using h x k
  have j := (integrable_const η (μ := μ)).add ((integrable_const (1 : ℝ)).indicator u.2.measurableSet)
  have z := integral_mono (integrable_finsetSum F (fun g _ => l g))
    (j.const_mul (F.card : ℝ)) pt
  have ind : (∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real U :=
    integral_indicator_one u.2.measurableSet
  simp only [Pi.add_apply,integral_finsetSum _ (fun g _ => l g),e,
    Finset.sum_const,nsmul_eq_mul,integral_const_mul,integral_add (integrable_const η)
      ((integrable_const (1 : ℝ)).indicator u.2.measurableSet),ind,
    integral_const,probReal_univ,one_smul] at z
  have pos : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr f)
  exact (le_of_mul_le_mul_left z pos).trans_lt (by linarith)

omit [ContinuousConstSMul G X] in
lemma price (p : State T η X) (a : 0 < η) (h : μ.real p.Pᶜ < 2*η) :
    μ.real {x | ¬ Captures (linked p) T x} < ((T.card : ℝ)+3)*η := by
  let V (g : G) := (g • ·) ⁻¹' p.D
  have l : {x | ¬ Captures (linked p) T x} ⊆ p.Pᶜ ∪ (p.D ∪ ⋃ g ∈ T, V g) := by
    intro x e
    by_cases u : x ∈ p.P
    · right
      by_contra k
      apply e
      intro g hg
      rcases p.cross _ hg x (Or.inl u) with r|r|r
      · exact (k (Or.inl r)).elim
      · exact (k (Or.inr (mem_iUnion₂.mpr ⟨g,hg,r⟩))).elim
      exact r.2.2
    exact Or.inl u
  have m : μ.real p.D ≤ η := (p.cost _ inferInstance inferInstance).trans
    (mul_le_of_le_one_right a.le measureReal_le_one)
  have n : μ.real (⋃ g ∈ T, V g) ≤ T.card * η := by
    apply (measureReal_biUnion_finset_le T V).trans
    have e (g) : μ.real (V g) = μ.real p.D :=
      congrArg ENNReal.toReal (SMulInvariantMeasure.measure_preimage_smul g p.cd.2.measurableSet)
    simp only [e,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left m (by positivity)
  apply (measureReal_mono l).trans_lt
  apply (measureReal_union_le _ _).trans_lt
  linarith [measureReal_union_le (μ := μ) p.D (⋃ g ∈ T, V g)]

end Paper9.Tower.Sweep
