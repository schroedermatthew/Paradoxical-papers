import Paper5.CoindCharge
import Paper5.BoundarySubgroup

/-!
# Coinduction along a free subgroup embedding (§9.2)

Work with the actual subgroup in the definition of coinduction and use
the given injective homomorphism to identify it with its abstract source.
-/

noncomputable section

namespace Paper5.Scale

open Paper4 TopologicalSpace

variable {Γ Δ : Type*} [Group Γ] [Group Δ] (ρ : Δ →* Γ) (hρ : Function.Injective ρ)
    (X : Type*) [MulAction Δ X]

@[instance_reducible] def viaRange : MulAction ρ.range X :=
  MulAction.compHom X (MonoidHom.ofInjective hρ).symm.toMonoidHom

abbrev induced := @Coind Γ _ ρ.range X (viaRange ρ hρ X)

instance continuous_viaRange [TopologicalSpace X] [ContinuousConstSMul Δ X] :
    letI := viaRange ρ hρ X
    ContinuousConstSMul ρ.range X := by
  let _ := viaRange ρ hρ X
  exact ⟨fun g => continuous_const_smul ((MonoidHom.ofInjective hρ).symm g)⟩

variable {ρ hρ X}

theorem shift_right (f : induced ρ hρ X) (g : Γ) (u : Δ) :
    f.val (g * ρ u) = u⁻¹ • f.val g := by
  have e := f.property g (MonoidHom.ofInjective hρ u)
  change f.val (g * ρ u) = (MonoidHom.ofInjective hρ).symm ((MonoidHom.ofInjective hρ u)⁻¹) •
    f.val g at e
  rw [map_inv, MulEquiv.symm_apply_apply] at e
  exact e

def evaluate (f : induced ρ hρ X) : X := f.val 1

theorem continuous_evaluate [TopologicalSpace X] :
    Continuous (evaluate : induced ρ hρ X → X) :=
  (continuous_apply (1 : Γ)).comp continuous_subtypeVal

theorem eval_equivariant (u : Δ) (f : induced ρ hρ X) : evaluate (ρ u • f) = u • evaluate f := by
  change f.val ((ρ u)⁻¹ * 1) = u • f.val 1
  simpa using shift_right f 1 u⁻¹

variable [TopologicalSpace X] [ContinuousConstSMul Δ X] [CompactSpace X] [Nonempty X]

theorem induced_charge (ρ : Δ →* Γ) (hρ : Function.Injective ρ)
    {R : Type*} [CommRing R] (μ : Charge Δ X R) :
    Nonempty (Charge Γ (induced ρ hρ X) R) := by
  let _ := viaRange ρ hρ X
  let ν : Charge ρ.range X R :=
    ⟨μ.val, μ.unit, fun d => μ.inv ((MonoidHom.ofInjective hρ).symm d)⟩
  exact Coind.charge ν

instance word_nonempty : Nonempty (Word Bool) := ⟨Word.empty⟩

variable (φ : Base →* Γ) (hφ : Function.Injective φ)

abbrev compactFactor := induced φ hφ (Word Bool)

abbrev endFactor (n : ℕ) :=
  induced (φ.comp (inclusion n)) (hφ.comp (inclusion_injective n)) (ends (Basis n))

theorem compact_charge : Nonempty (Charge Γ (compactFactor φ hφ) ℤ) :=
  induced_charge φ hφ (lemma1a Bool)

theorem end_charge (n : ℕ) : Nonempty (Charge Γ (endFactor φ hφ n) (ZMod (n + 1))) := by
  have μ : Charge (FreeGroup (Basis n)) (ends (Basis n)) (ZMod (n + 1)) := by
    have h := lemma1b (Basis n)
    rw [show Fintype.card (Basis n) - 1 = n+1 by simp [Basis]] at h
    exact h
  exact induced_charge _ _ μ

end Paper5.Scale
