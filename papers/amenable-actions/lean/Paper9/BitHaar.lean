import Paper9.BitGamma
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Prod

/-! §9.6, final example. Uniform binary lamps and arbitrary invariant
base probability give an invariant probability on the quotient. -/

open Set TopologicalSpace MeasureTheory Measure
open scoped Classical
noncomputable section
namespace Paper9.Bits

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}
  (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)

section
variable [Countable I] [MeasurableSpace (I → ZMod 2)] [BorelSpace (I → ZMod 2)]

theorem uniform_bits (I H : Type) [Countable I] [Group H] [MulAction H I]
    [MeasurableSpace (I → ZMod 2)] [BorelSpace (I → ZMod 2)] :
    ∃ μ : Measure (I → ZMod 2), IsProbabilityMeasure μ ∧
      (∀ i, MeasurePreserving (toggle i) μ μ) ∧
      (∀ g : H, MeasurePreserving (fun z i => z (g⁻¹ • i)) μ μ) := by
  let W : PositiveCompacts (I → ZMod 2) := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := addHaarMeasure W
  have prob : IsProbabilityMeasure μ := ⟨addHaarMeasure_self⟩
  refine ⟨μ,prob,?_,?_⟩
  · intro i
    let d : I → ZMod 2 := fun j => if j = i then 1 else 0
    have eq : toggle i = fun z => d + z := by
      ext z j
      by_cases h : j = i <;> simp [d,toggle,h]
    rw [eq]
    exact measurePreserving_add_left μ d
  intro g
  let f : (I → ZMod 2) →+ (I → ZMod 2) :=
    ⟨⟨fun z i => z (g⁻¹ • i),rfl⟩,fun _ _ => rfl⟩
  have c : Continuous f := continuous_pi fun _ => continuous_apply _
  have s : Function.Surjective f := fun z =>
    ⟨fun i => z (g • i),funext fun i => congrArg z (smul_inv_smul _ _)⟩
  have : (μ.map f).IsAddHaarMeasure := isAddHaarMeasure_map_of_isFiniteMeasure μ f c s
  refine ⟨c.measurable,?_⟩
  change μ.map f = μ
  apply (addHaarMeasure_unique _ W).trans
  change μ.map f univ • μ = μ
  rw [Measure.map_apply c.measurable MeasurableSet.univ,preimage_univ,measure_univ,one_smul]

end

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace (Space U)] [BorelSpace (Space U)] [Countable I]

theorem invariant_lift (ν : Measure Y) [IsProbabilityMeasure ν] [SMulInvariantMeasure H Y ν] :
    ∃ μ : Measure (Space U), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (Gamma hU) (Space U) μ ∧
      ∀ D : Set Y, MeasurableSet D → μ (base ⁻¹' D) = ν D := by
  let Z := I → ZMod 2
  let := borel (I → ZMod 2)
  have : BorelSpace (I → ZMod 2) := ⟨rfl⟩
  obtain ⟨lam,p,t,s⟩ := uniform_bits I H
  let η := ν.prod lam
  let μ := η.map (mk U)
  have m : Measurable (mk U) := (isQuotientMap_mk U).continuous.measurable
  have prob : IsProbabilityMeasure μ :=
    ⟨by rw [show μ = η.map (mk U) from rfl,Measure.map_apply m MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  have move (f : Space U ≃ₜ Space U) (g : (Y × Z) → Y × Z)
      (pres : MeasurePreserving g η η) (eq : f ∘ mk U = mk U ∘ g) :
      MeasurePreserving f μ μ := by
    refine ⟨f.continuous.measurable,?_⟩
    unfold μ
    rw [Measure.map_map f.continuous.measurable m,eq,← Measure.map_map m pres.measurable,
      pres.map_eq]
  have inv (f : Space U ≃ₜ Space U) (hf : f ∈ Gamma hU) : MeasurePreserving f μ μ := by
    induction hf using Subgroup.closure_induction with
    | one => exact MeasurePreserving.id μ
    | mem f h =>
      rcases h with ⟨i,rfl⟩|⟨g,rfl⟩
      · exact move _ _ ((MeasurePreserving.id ν).prod (t i))
          (funext fun p => changeBit_mk hU i p.1 p.2)
      exact move _ _ ((measurePreserving_smul g ν).prod (s g))
        (funext fun p => shift_mk (hU := hU) g p.1 p.2)
    | mul g f _ _ hg hf => exact hg.comp hf
    | inv f _ h =>
      refine ⟨f.symm.continuous.measurable,?_⟩
      change μ.map f.symm = μ
      exact (congrArg (Measure.map f.symm) h.map_eq.symm).trans (by
        rw [Measure.map_map f.symm.continuous.measurable h.measurable]
        simp)
  refine ⟨μ,prob,⟨fun f _ h => (inv f.val f.property).measure_preimage h.nullMeasurableSet⟩,?_⟩
  intro D h
  unfold μ
  rw [Measure.map_apply m ((base_continuous U).measurable h)]
  have e : mk U ⁻¹' (base ⁻¹' D) = D ×ˢ (univ : Set Z) := by
    ext p
    simp
  rw [e,Measure.prod_prod,measure_univ,mul_one]

end Paper9.Bits
