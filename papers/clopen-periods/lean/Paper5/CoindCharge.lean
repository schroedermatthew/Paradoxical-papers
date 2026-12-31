import Paper5.Coind
import Paper5.ChargeProduct

/-! # Invariant charges on the coinduced action (Lemma 3(b)) -/
namespace Paper5.Coind

/-- Carry the product charge through the coordinate identification in Lemma 3(b). -/
noncomputable def chargeValue {Γ : Type*} [Group Γ] {Δ : Subgroup Γ} {X : Type*} [MulAction Δ X]
    [TopologicalSpace X] [ContinuousConstSMul Δ X] [CompactSpace X] [Nonempty X]
    {R : Type*} [CommRing R] (μ : Charge Δ X R) : Charge Γ (Coind Δ X) R := by
  let _ : MulAction Γ (Γ ⧸ Δ → X) := productAction Δ X
  let _ : ContinuousConstSMul Γ (Γ ⧸ Δ → X) := product_continuous
  let ν := Charge.permutedValue (Γ := Γ) (T := Γ ⧸ Δ) μ coordinates_permuted
  refine ν.push (coords Δ X).symm.toContinuousMap fun g z => ?_
  apply (coords Δ X).injective
  change coords Δ X ((coords Δ X).symm (g • z)) = coords Δ X (g • (coords Δ X).symm z)
  rw [Homeomorph.apply_symm_apply, coords_smul, Homeomorph.apply_symm_apply]

theorem charge {Γ : Type*} [Group Γ] {Δ : Subgroup Γ} {X : Type*} [MulAction Δ X]
    [TopologicalSpace X] [ContinuousConstSMul Δ X] [CompactSpace X] [Nonempty X]
    {R : Type*} [CommRing R] (μ : Charge Δ X R) : Nonempty (Charge Γ (Coind Δ X) R) :=
  ⟨chargeValue μ⟩

end Paper5.Coind

namespace Paper5

/-- Lemma 3(b), including the topology and evaluation map before any
assumption that a charge exists on the original action. -/
theorem lemma3b_printed {Γ : Type*} [Group Γ] [Countable Γ] {Δ : Subgroup Γ}
    {X : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [TotallyDisconnectedSpace X]
    [MulAction Δ X] [ContinuousConstSMul Δ X] {R : Type*} [CommRing R] :
    Nonempty (Coind Δ X) ∧ CompactSpace (Coind Δ X) ∧
    TopologicalSpace.MetrizableSpace (Coind Δ X) ∧ TotallyDisconnectedSpace (Coind Δ X) ∧
    ContinuousConstSMul Γ (Coind Δ X) ∧
    Continuous (Coind.eval : Coind Δ X → X) ∧
    Function.Surjective (Coind.eval : Coind Δ X → X) ∧
    (∀ (δ : Δ) (f : Coind Δ X), Coind.eval ((δ : Γ) • f) = δ • Coind.eval f) ∧
    (Nonempty (ClopenCharge Δ X R) → Nonempty (ClopenCharge Γ (Coind Δ X) R)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Coind.continuous_eval, Coind.surjective_eval, Coind.eval_smul, ?_⟩
  rintro ⟨μ⟩
  exact ⟨(Coind.chargeValue μ.toCharge).toClopen⟩

end Paper5
