import Mathlib.MeasureTheory.Group.Action
import Mathlib.Probability.UniformOn
import Paper8.TowerDefs

/-! §1. Invariant probabilities obstruct comparison, and their absence
forces infinitude of a nonempty space. -/

open Set MeasureTheory ProbabilityTheory
namespace Paper8

def NoInvariantProbability (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] : Prop :=
  ¬ ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]

/-- Normalized counting measure on a finite nonempty space is preserved
by each permutation coming from the group. -/
theorem NoInvariantProbability.infinite [Nonempty X] [MeasurableSingletonClass X]
    (h : NoInvariantProbability G X) : Infinite X := by
  by_contra! hfin
  let : Fintype X := Fintype.ofFinite X
  refine h ⟨uniformOn univ,inferInstance,⟨?_⟩⟩
  intro g s hs
  have hm := measurable_of_countable (fun x : X => g • x)
  rw [uniformOn_univ, uniformOn_univ, Measure.count_apply (hm hs),
    Measure.count_apply hs, encard_preimage_of_bijective (MulAction.bijective g)]

variable [TopologicalSpace X] [BorelSpace X] [ContinuousConstSMul G X]

/-- The source sets can overlap. The target pieces are disjoint, so the
sum of their measures equals the measure of their union. -/
theorem Compares.one_le_measure {V : Set X} (hc : Compares G V)
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] :
    1 ≤ μ V := by
  obtain ⟨I,_,U,g,ho,cover,inside,sep⟩ := hc
  let D (i : I) := (fun y : X => (g i)⁻¹ • y) ⁻¹' U i
  have hd (i : I) : MeasurableSet (D i) :=
    ((ho i).preimage (continuous_const_smul _)).measurableSet
  have hm (i : I) : μ (D i) = μ (U i) := measure_preimage_smul _ _ _
  have sub : ⋃ i, D i ⊆ V := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    simpa only [smul_inv_smul] using inside i ((g i)⁻¹ • y) hi
  have pair : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro y hi hj
    exact hij (sep i j ((g i)⁻¹ • y) ((g j)⁻¹ • y) hi hj (by rw [smul_inv_smul,smul_inv_smul]))
  calc
    1 = μ Set.univ := measure_univ.symm
    _ ≤ μ (⋃ i, U i) := measure_mono (fun x _ => mem_iUnion.mpr (cover x))
    _ ≤ ∑' i, μ (U i) := measure_iUnion_le _
    _ = ∑' i, μ (D i) := tsum_congr (fun i => (hm i).symm)
    _ = μ (⋃ i, D i) := (measure_iUnion pair hd).symm
    _ ≤ μ V := measure_mono sub

/-- Two disjoint nonempty open sets cannot both have full probability. -/
theorem noInvariantProbability_of_comparison [Nontrivial X] [T2Space X]
    (hc : ∀ V : Set X, IsOpen V → V.Nonempty → Compares G V) :
    NoInvariantProbability G X := by
  rintro ⟨μ,hprob,hinv⟩
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation hxy
  have hU := (hc U hu ⟨x,hx⟩).one_le_measure μ
  have hV := (hc V hv ⟨y,hy⟩).one_le_measure μ
  have hz : μ Uᶜ = 0 := (prob_compl_eq_zero_iff hu.measurableSet).mpr
    (le_antisymm prob_le_one hU)
  have he : μ V ≤ μ Uᶜ := measure_mono (fun _ hV' hU' => Set.disjoint_left.mp hd hU' hV')
  exact one_ne_zero (le_antisymm ((hV.trans he).trans_eq hz) zero_le_one)

end Paper8
