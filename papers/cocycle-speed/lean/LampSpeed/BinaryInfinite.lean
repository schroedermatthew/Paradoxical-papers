import LampSpeed.Binary
import LampSpeed.PhaseTruncation
import LampSpeed.Lower

/-! Section 5. Two applications of Theorem A. A measurable change of
origin cannot reduce the speed to one across a rank drop. A binary
encoding of a positive-rank source must have an infinite first moment. -/

open MeasureTheory Filter LampSpeed.Strip LampSpeed.Wreath
open scoped ENNReal
noncomputable section
namespace LampSpeed

variable {M N X : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X} [IsProbabilityMeasure μ]
  {r s : ℕ}

namespace Phase

/-- Includes the case of two lamps to one. No integrability assumption on
the measurable origin f is needed. -/
theorem no_unit_change (t : Transport (Wreath M) N μ)
    (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤)
    (gen : Fin s → N) (hg : Submodule.span R (Set.range gen) = ⊤)
    (drop : rank N < rank M)
    (ht : Integrable (fun x => (length gen hg (t.C tau x) : ℝ)) μ)
    (hl : ∀ j, Integrable (fun x => (length gen hg (t.C (put (z j)) x) : ℝ)) μ)
    (f : X → ℝ) (hf : AEMeasurable f μ) :
    ¬ ∀ᵐ x ∂μ, t.height tau x = 1 + f ((tau : Wreath M) • x) - f x := by
  intro he
  let : Countable M := countable_lamps z hz
  have hm := moment_of_generators t (wordNorm gen hg) z hz ht hl
  have ho : t.mean tau = 1 :=
    mean_after_change (t.pmp tau) hf (t.integrable_height _ hm tau) he
  have h := (theoremA t z hz gen hg (by omega) ht hl).2
  rw [ho,abs_one,mul_one] at h
  exact (show (rank N : ℝ) < rank M by exact_mod_cast drop).not_ge h

end Phase
namespace Binary

/-- The infinite cost is witnessed by the shift or an actual lamp generator. -/
theorem infinite_generator (t : Transport (Wreath M) Bits μ)
    (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤) (hk : 0 < rank M) :
    ∃ g : Wreath M, (g = tau ∨ ∃ j, g = put (z j)) ∧
      (∫⁻ x, (length gen generated (t.C g x) : ℝ≥0∞) ∂μ) = ∞ := by
  by_contra! h
  have hi (g : Wreath M) (hg : g = tau ∨ ∃ j, g = put (z j)) :
      Integrable (fun x => (length gen generated (t.C g x) : ℝ)) μ := by
    have hm : Measurable (fun x => (length gen generated (t.C g x) : ℝ)) :=
      (measurable_of_countable (fun y => (length gen generated y : ℝ))).comp (t.meas g)
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall fun x => Nat.cast_nonneg _)).mp
    simpa only [ENNReal.ofReal_natCast] using h g hg
  exact zero_target_impossible t z hz gen generated hk rank_zero (hi _ (Or.inl rfl))
    (fun j => hi _ (Or.inr ⟨j,rfl⟩))

/-- The binary example over a free ergodic pmp action equipped with an
increasing finite Borel exhaustion of its orbit relation. -/
theorem infinite_mean [StandardBorelSpace X] [MeasurableConstSMul (Wreath M) X]
    (E : Exhaustion (Wreath M) X)
    (pmp : ∀ g : Wreath M, MeasurePreserving (fun x : X => g • x) μ μ)
    (erg : ErgodicSMul (Wreath M) X μ)
    (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤) (hk : 0 < rank M) :
    ∃ t : Transport (Wreath M) Bits μ,
      (∀ g x, (t.C g x).ht = g.ht) ∧
      (∀ g x, t.C g x = 1 ↔ g = 1) ∧ (∀ x, t.label x = 0) ∧
      ∃ g : Wreath M, (g = tau ∨ ∃ j, g = put (z j)) ∧
        (∫⁻ x, (length gen generated (t.C g x) : ℝ≥0∞) ∂μ) = ∞ := by
  let : Countable M := countable_lamps z hz
  obtain ⟨t,h,k,l⟩ := exact_transport E μ pmp erg
  exact ⟨t,h,k,l,infinite_generator t z hz hk⟩

end Binary
end LampSpeed
