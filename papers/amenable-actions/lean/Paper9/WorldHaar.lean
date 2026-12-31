import Paper9.WorldFull

/-! The normalized Haar probability and its uniqueness. -/
open Set TopologicalSpace MeasureTheory Measure
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    [Countable G] [MeasurableSpace (Space G K)] [BorelSpace (Space G K)]

theorem unique : OnlyOne (Lamp G K) (Space G K) := by
  let W : PositiveCompacts (Space G K) := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := haarMeasure W
  have prob : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  have uniq (ν : Measure (Space G K)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
      ν = μ := by
    exact (haarMeasure_unique ν W).trans (by
      change ν univ • μ = μ
      rw [measure_univ,one_smul])
  refine ⟨μ,⟨prob,⟨?_⟩⟩,?_⟩
  · intro a S hs
    let f : Space G K →* Space G K :=
      ⟨⟨fun x u => x (go a.move⁻¹ u),rfl⟩,fun _ _ => rfl⟩
    have c : Continuous f := continuous_pi fun _ => continuous_apply _
    have sur : Function.Surjective f := by
      intro x
      exact ⟨fun u => x (go a.move u),funext fun u =>
        congrArg x (by simp : go a.move (go a.move⁻¹ u) = u)⟩
    have : (μ.map f).IsHaarMeasure := isHaarMeasure_map_of_isFiniteMeasure μ f c sur
    have : IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply c.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
    let b : Space G K := fun u => a.mask (go a.move⁻¹ u)
    have h : MeasurePreserving f μ μ := ⟨c.measurable,uniq _⟩
    exact ((measurePreserving_mul_left μ b).comp h).measure_preimage hs.nullMeasurableSet
  · rintro ν ⟨p,q⟩
    have := full_invariant ν
    exact uniq ν

end Paper9.UniversalCase
