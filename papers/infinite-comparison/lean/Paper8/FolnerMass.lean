import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Paper8.TowerMass
import Paper8.Invariant

/-! §1.1. A family covering the group twice cannot have disjoint
translates in the presence of an invariant probability and (1). -/

open Finset MeasureTheory
namespace Paper8.Tower
variable {I G X : Type} [Fintype I]

lemma mass_twice (B : I → Set G) (cov : ∀ x : G, ∃ i j, i ≠ j ∧ x ∈ B i ∧ x ∈ B j)
    (u : Weights G) (hu : ∀ h, 0 ≤ u h) (ht : ∑' h, u h = 1) :
    2 ≤ ∑ i, mass (B i) u := by
  classical
  have h : HasSum (fun h => ∑ i, (B i).indicator u h) (∑ i, mass (B i) u) :=
    hasSum_sum fun i _ => (u.memℓp.summable_of_one.indicator (B i)).hasSum
  have s : HasSum (u : G → ℝ) 1 := by rw [← ht]; exact u.memℓp.summable_of_one.hasSum
  rw [show (2 : ℝ) = 1+1 by norm_num]
  refine hasSum_le ?_ (s.add s) h
  intro x
  obtain ⟨i,j,hij,hi,hj⟩ := cov x
  have l := sum_le_sum_of_subset_of_nonneg (f := fun k => (B k).indicator u x)
    (subset_univ ({i,j} : Finset I)) (fun k _ _ => Set.indicator_nonneg (fun r _ => hu r) x)
  simpa [Finset.sum_pair hij,Set.indicator_of_mem hi,Set.indicator_of_mem hj] using l

variable [Group G] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X]

theorem obstruction (ha : TopologicallyAmenable G X)
    (g : I → G) (B : I → Set G)
    (cov : ∀ x : G, ∃ i j, i ≠ j ∧ x ∈ B i ∧ x ∈ B j)
    (dis : ∀ i j x y, x ∈ B i → y ∈ B j → g i * x = g j * y → i = j) :
    NoInvariantProbability G X := by
  classical
  rintro ⟨ν,hν,inv⟩
  let δ : ℝ := 1 / (Fintype.card I + 1 : ℝ)
  have small : Fintype.card I * δ < 1 := by
    rw [show (Fintype.card I : ℝ) * δ = Fintype.card I / (Fintype.card I + 1 : ℝ)
      by simp [δ,div_eq_mul_inv]]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨μ,hμ,hp,ht,he⟩ := ha (univ.image g) δ (by unfold δ; positivity)
  let D (i : I) := (fun x => g i * x) '' B i
  have hd : ∀ i j x, x ∈ D i → x ∈ D j → i = j := by
    rintro i j _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact dis i j x y hx hy hyx.symm
  let w (i : I) (x : X) := mass (D i) (μ x)
  let v (i : I) (x : X) := w i (g i • x)
  have hw (i : I) : Continuous (w i) := (continuous_mass _).comp hμ
  have hv (i : I) : Continuous (v i) := (hw i).comp (continuous_const_smul _)
  have integ {f : X → ℝ} (h : Continuous f) : Integrable f ν :=
    integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)
  have upper (x : X) : ∑ i, w i x ≤ 1 := sum_mass_le_one _ (hp x) (ht x) D hd
  have lower (x : X) : 2 - Fintype.card I * δ ≤ ∑ i, v i x := by
    have b (i : I) : mass (B i) (μ x) ≤ v i x + δ := by
      have h := move_estimate (B i) (D i) (g i) (μ x) (μ (g i • x))
        (fun z => ⟨fun hz => ⟨z,hz,rfl⟩,by
          rintro ⟨y,hy,heq⟩; exact mul_left_cancel heq ▸ hy⟩)
      have l : -δ < v i x - mass (B i) (μ x) :=
        (abs_lt.mp (h.trans_lt (he _ (mem_image_of_mem _ (mem_univ i)) x))).1
      linarith
    have est := (mass_twice B cov _ (hp x) (ht x)).trans (sum_le_sum (fun i _ => b i))
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at est
    linarith only [est]
  have eq : (∫ x, ∑ i, v i x ∂ν) = ∫ x, ∑ i, w i x ∂ν := by
    rw [integral_finsetSum _ (fun i _ => integ (hv i)),
      integral_finsetSum _ (fun i _ => integ (hw i))]
    exact sum_congr rfl fun i _ => (measurePreserving_smul (g i) ν).integral_comp
      (MeasurableEquiv.smul (g i)).measurableEmbedding (w i)
  have up := integral_mono (integ (continuous_finsetSum _ (fun i _ => hw i)))
    (integrable_const (1:ℝ)) upper
  have lo := integral_mono (integrable_const (2 - Fintype.card I * δ))
    (integ (continuous_finsetSum _ (fun i _ => hv i))) lower
  have contr := lo.trans (eq.le.trans up)
  simp only [integral_const,probReal_univ,one_smul] at contr
  linarith only [small,contr]

end Paper8.Tower
