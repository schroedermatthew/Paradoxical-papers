import LampSpeed.BinaryInfinite
import LampSpeed.Attained
import LampSpeed.Partitions
import LampSpeed.Folner
import LampSpeed.Restrict

/-! §5. An unconditional binary example. The action in Theorem B with b=1
has just the Bernoulli factor. Finite partitions from the companion paper
supply the conull exhaustion, so no orbit theorem is required as an input. -/

open MeasureTheory LampSpeed.Strip LampSpeed.Wreath
open scoped ENNReal
noncomputable section
namespace LampSpeed.Binary

theorem exhausted_action (k : ℕ) (hk : 0 < k) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : MulAction (Wreath (Fin k → R)) Y) (ν : Measure Y),
      StandardBorelSpace Y ∧ IsProbabilityMeasure ν ∧ MeasurableConstSMul (Wreath (Fin k → R)) Y ∧
      (∀ g : Wreath (Fin k → R), MeasurePreserving (fun y : Y => g • y) ν ν) ∧
      ErgodicSMul (Wreath (Fin k → R)) Y ν ∧ Nonempty (Exhaustion (Wreath (Fin k → R)) Y) := by
  obtain ⟨X,m,act,μ,t,hstd,hp,he,hfree,_⟩ := theoremB k 1 hk (by decide)
  let : MeasurableConstSMul (Wreath (Fin k → R)) X := ⟨fun g => (t.pmp g).measurable⟩
  obtain ⟨P,hm,hc,ho,ha⟩ := ae_partitions (rightFolner (Fin k → R)) μ
  exact restrict_free μ t.pmp he hfree P hm hc ho ha

/-- A free, ergodic, probability preserving action for each positive rank,
with exact height, trivial kernel and infinite mean on one of the standard
generators. All parts of the witness are constructed. -/
theorem nonintegrable (k : ℕ) (hk : 0 < k) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : MulAction (Wreath (Fin k → R)) Y)
      (ν : Measure Y) (t : Transport (Wreath (Fin k → R)) Bits ν),
      StandardBorelSpace Y ∧ IsProbabilityMeasure ν ∧
      ErgodicSMul (Wreath (Fin k → R)) Y ν ∧
      (∀ y : Y, ∀ g : Wreath (Fin k → R), g • y = y → g = 1) ∧
      Measurable (Function.uncurry t.C) ∧
      (∀ g x, (t.C g x).ht = g.ht) ∧
      (∀ g x, t.C g x = 1 ↔ g = 1) ∧ (∀ x, t.label x = 0) ∧
      rank Bits = 0 ∧ ∃ g, (g = tau ∨ ∃ j, g = put (Pi.basisFun R (Fin k) j)) ∧
        (∫⁻ x, (length gen generated (t.C g x) : ℝ≥0∞) ∂ν) = ∞ := by
  obtain ⟨Y,m,act,ν,hstd,hp,hsm,hpmp,he,⟨E⟩⟩ := exhausted_action k hk
  let z := Pi.basisFun R (Fin k)
  obtain ⟨t,hh,ht,hl,hg⟩ := infinite_mean E hpmp he z z.span_eq (by rwa [rank_power])
  exact ⟨Y,m,act,ν,t,hstd,hp,he,E.free,measurable_from_prod_countable_right t.meas,
    hh,ht,hl,rank_zero,hg⟩

end LampSpeed.Binary
