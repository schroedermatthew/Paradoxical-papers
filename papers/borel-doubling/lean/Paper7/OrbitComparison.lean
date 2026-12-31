import Paper7.CountableOrbit
import Paper7.TestActions

/-! # Paper 7, §3.6. Isomorphic orbit relations and different finite packings

Both actions are compact. Tags are moved by the full permutation group
on two symbols. The bijection is required to respect the orbits of the
given action, and both directions of the orbit comparison are included.
-/

open Paper7.Arrays.Example (Γ)
open scoped Paper7.Auto
namespace Paper7.TreeGame

/-- Section 3.6. The double is finitely paradoxical, while its Borel
orbit relation is isomorphic to the one on the original space. -/
theorem orbit_comparison :
    ClopenEquiv (Γ 2) (X 2) 3 2 ∧ ¬ Flow.HasProbability (Γ 2) (X 2) ∧
    ¬ Packs (Γ 2) (X 2) 2 1 ∧
    Packs (Γ 2 × Equiv.Perm (Fin 2)) (X 2 × Fin 2) 2 1 ∧
    ∃ w : X 2 × Fin 2 ≃ᵐ X 2, (∀ p, ∃ g : Γ 2, g • p.1 = w p) ∧
      ∀ p q, MulAction.orbitRel (Γ 2 × Equiv.Perm (Fin 2)) (X 2 × Fin 2) p q ↔
        MulAction.orbitRel (Γ 2) (X 2) (w p) (w q) := by
  let := Arrays.Example.countable 2
  let : MetricSpace (X 2) := TopologicalSpace.metrizableSpaceMetric _
  have hg : ∀ g : Γ 2, Measurable (fun x : X 2 => g • x) :=
    fun g => (continuous_const_smul g).measurable
  have h := tree_upper 2
  have four : ClopenEquiv (Γ 2) (X 2) 4 2 := h.above (by decide) (by decide)
  exact ⟨h,Flow.no_probability hg h.packs,no_packing (k := 1) (by decide),
    Auto.pack_pairs four.packs,Unrestricted.orbit_iso hg h.packs⟩

end Paper7.TreeGame
