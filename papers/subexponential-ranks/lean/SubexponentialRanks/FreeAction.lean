import SubexponentialRanks.FreeBits

/-! # §6.2. Inequality (12) and the failure probability on the binary free part -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

namespace Binary
instance : MulAction Γ Ω where
  smul := shift
  one_smul := by intro x; change shift 1 x = x; funext a; simp [shift]
  mul_smul := by intro g h x; change shift (g*h) x = shift g (shift h x); funext a; simp [shift,mul_assoc]

theorem measurable_shift (s : Γ) : Measurable fun x : Ω => s • x :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem preserve (s : Γ) : MeasurePreserving (fun x : Ω => s • x) law law := by
  refine ⟨measurable_shift _,?_⟩
  have e := (projection.comp (measurePreserving_translate s)).map_eq
  have q : read ∘ translate s = shift s ∘ read := funext (comm s)
  rw [q,← Measure.map_map (show Measurable (shift s) from measurable_shift s) projection.measurable,projection.map_eq] at e
  exact e

abbrev Vb := freePoints Γ Ω
abbrev ρ := freeRestrict Γ law
def Tb (s : Bool) (x : Vb) : Vb := generator s • x

theorem null : law (freePoints Γ Ω)ᶜ = 0 := by
  refine measure_mono_null ?_ conull
  intro x h
  change ∃ g, g ≠ 1 ∧ shift g x = x
  by_contra! a
  exact h (fun g l => a g l)

instance : IsProbabilityMeasure ρ := isProbabilityMeasure_free measurable_shift null

theorem binary_gap : Gap ρ Tb := by
  intro A h
  let B : Set Ω := Subtype.val '' A
  have m : MeasurableSet B := (MeasurableEmbedding.subtypeVal
    (measurableSet_freePoints measurable_shift)).measurableSet_image.mpr h
  have sub : MeasurePreserving (Subtype.val : Vb → Ω) ρ law :=
    measurePreserving_coe measurable_shift null
  have pre : Subtype.val ⁻¹' B = A := Subtype.val_injective.preimage_image A
  have q (s) : law.real (((shift (generator s) ⁻¹' B) ∆ B)) = ρ.real ((Tb s ⁻¹' A) ∆ A) := by
    rw [← sub.measureReal_preimage ((m.preimage (show Measurable (shift (generator s)) from measurable_shift _)).symmDiff m).nullMeasurableSet]
    have e : Subtype.val ⁻¹' ((shift (generator s) ⁻¹' B) ∆ B) = (Tb s ⁻¹' A) ∆ A := by
      ext x
      have a (y : Vb) : y.val ∈ B ↔ y ∈ A := by
        change y ∈ Subtype.val ⁻¹' B ↔ _
        rw [pre]
      simp only [mem_preimage,Set.mem_symmDiff,
        show shift (generator s) x.val = (Tb s x).val from rfl,a]
    rw [e]
  have z := lemma8 B m
  rw [q,q,← sub.measureReal_preimage m.nullMeasurableSet,pre] at z
  exact z


theorem quantitative {f : Vb → ℤ} (m : Measurable f) : 1/30 < delta ρ Tb f :=
  lemma8_consequence (fun s => measurePreserving_smul_free measurable_shift preserve null (generator s))
    binary_gap m

#print axioms binary_gap
#print axioms quantitative
end Binary
end SubexponentialRanks.Shift
