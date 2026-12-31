import Paper7.AutoCompression
import Paper7.ProbabilityInvariant
import Paper7.SurplusProbability
import Paper7.Amplification

/-!
# Paper 7, §4.4. Invariant probabilities on two copies

The action on a tagged point uses a group element on its first coordinate and
an arbitrary permutation on its second coordinate. We keep this instance scoped.
-/

open Function Set MeasureTheory
open scoped ENNReal

namespace Paper7.Auto

variable {G X : Type} [Group G] [MulAction G X]

scoped instance copiesAction {n : ℕ} : MulAction (G × Equiv.Perm (Fin n)) (X × Fin n) where
  smul u p := (u.1 • p.1, u.2 p.2)
  one_smul := by rintro ⟨x,i⟩; exact Prod.ext (one_smul G x) rfl
  mul_smul := by rintro ⟨g,p⟩ ⟨h,q⟩ ⟨x,i⟩; exact Prod.ext (mul_smul g h x) rfl

scoped instance copiesContinuous {n : ℕ} [TopologicalSpace X] [ContinuousConstSMul G X] :
    ContinuousConstSMul (G × Equiv.Perm (Fin n)) (X × Fin n) where
  continuous_const_smul u :=
    (continuous_fst.const_smul u.1).prodMk
      ((show Continuous u.2 from continuous_of_discreteTopology).comp continuous_snd)

/-- Split the original probability evenly across the two copies. -/
theorem probability_double [MeasurableSpace X] (h : Flow.HasProbability G X)
    (hg : ∀ g : G, Measurable (fun x : X => g • x)) :
    Flow.HasProbability (G × Equiv.Perm (Fin 2)) (X × Fin 2) := by
  obtain ⟨μ,hμ,inv⟩ := h
  let tag : Fin 2 → X → X × Fin 2 := fun i x => (x,i)
  have ht : ∀ i, Measurable (tag i) := fun _ => measurable_id.prodMk measurable_const
  let m : Fin 2 → Measure (X × Fin 2) := fun i => μ.map (tag i)
  refine ⟨(2 : ℝ≥0∞)⁻¹ • (m 0 + m 1),⟨?_⟩,?_⟩
  · have hm : ∀ i, m i univ = 1 := fun i => by
      simp [m,Measure.map_apply (ht i) MeasurableSet.univ]
    rw [smul_apply,add_apply,hm,hm,smul_eq_mul,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rintro ⟨g,p⟩
    let f : X × Fin 2 → X × Fin 2 := fun z => (g • z.1,p z.2)
    have hf : Measurable f := ((hg g).comp measurable_fst).prodMk
      ((measurable_of_finite p).comp measurable_snd)
    have swap : ∀ i, (m i).map f = m (p i) := by
      intro i
      change (μ.map (tag i)).map f = μ.map (tag (p i))
      rw [Measure.map_map hf (ht i)]
      change μ.map (tag (p i) ∘ (fun x : X => g • x)) = _
      rw [← Measure.map_map (ht (p i)) (hg g),inv]
    change Measure.map f _ = _
    rw [Measure.map_smul _ hf.aemeasurable,Measure.map_add _ _ hf,swap,swap]
    have e : m (p 0) + m (p 1) = m 0 + m 1 := by
      simpa only [Fin.sum_univ_two] using Equiv.sum_comp p m
    rw [e]

/-- The universal compression question in §4.4. -/
def UniversalCompression : Prop :=
  ∀ (G X : Type) [Group G] [Countable G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] [ContinuousConstSMul G X],
    ¬ Flow.HasProbability G X → FiniteCompression G X

/-- The halving question with arbitrary changes of labels. -/
def Halving : Prop :=
  ∀ (G X : Type) [Group G] [Countable G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] [ContinuousConstSMul G X],
    FiniteCompression (G × Equiv.Perm (Fin 2)) (X × Fin 2) → FiniteCompression G X

theorem UniversalCompression.halving (h : UniversalCompression) : Halving := by
  intro G X _ _ _ _ _ _ _ _ _ c
  apply h G X
  intro prob
  have p := probability_double prob (fun g => (continuous_const_smul g).measurable)
  obtain ⟨w,_,hm,hi,ho⟩ := c
  exact p.no_compression (fun g => (continuous_const_smul g).measurable) w hm hi ho

end Paper7.Auto
