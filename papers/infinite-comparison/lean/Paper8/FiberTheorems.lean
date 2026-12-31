import Paper8.FiberEquicontinuous
import Paper8.FiberStabilizer
import Paper8.FiberLemma
import Paper8.FiberDimensionBridge
import Paper8.FiberLocal
import Paper8.FiberMinimalComparison

/-! §§8.5–8.6. Theorem B and Corollary 9. Both comparison
statements cited from [LMW26] are proved directly. -/

open Set
namespace Paper8
open Fiber

variable {G X Y : Type} [Group G] [Countable G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MetricSpace Y] [Infinite Y]
    [MulAction G Y] {ρ : X → Y} {y : Y} {V : Set X}

/-- Theorem B(2), with the clopen comparison implication of §8.4. -/
theorem theoremB_2 (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    (hd : CountableDim (univ : Set (space he y)))
    (ha : TopologicallyAmenable (MulAction.stabilizer G y) (space he y))
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let : CompactSpace (space he y) := isCompact_iff_compactSpace.mp
    (show IsCompact (ρ ⁻¹' ({y} : Set Y)) from (isClosed_singleton.preimage hc).isCompact)
  let : ContinuousConstSMul (MulAction.stabilizer G y) (space he y) :=
    ⟨fun g => ((continuous_const_smul g.val).comp continuous_subtypeVal).subtype_mk _⟩
  exact compare_of_models hm hc hs he hy (clopen_comparison _) ha hd.models hv hne

/-- Theorem B(2) applies in particular to a single finite-dimensional
fiber when the action on the ambient space is topologically amenable. -/
theorem theoremB_finite_dimensional_fiber (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    {d : ℕ} (hd : DimLE (univ : Set (space he y)) d)
    (ha : TopologicallyAmenable G X)
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let : CompactSpace (space he y) := isCompact_iff_compactSpace.mp
    (show IsCompact (ρ ⁻¹' ({y} : Set Y)) from (isClosed_singleton.preimage hc).isCompact)
  refine theoremB_2 (y := y) hm hc hs he hy
    ⟨fun _ => univ,fun _ => d, (iUnion_const _).symm,fun _ => ⟨isCompact_univ,hd⟩⟩ ?_ hv hne
  exact (ha.subgroup (MulAction.stabilizer G y)).factorDomain
    Subtype.val continuous_subtypeVal (fun _ _ => rfl)

/-- Theorem B, stated with all three alternatives together. Only the
middle branch invokes the §8.4 clopen comparison input. -/
theorem theoremB (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    (h : StabilizerBound (MulAction.stabilizer G y) ∨
      CountableDim (univ : Set (space he y)) ∧
        TopologicallyAmenable (MulAction.stabilizer G y) (space he y) ∨
      EquicontinuousFiber G ρ y)
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  rcases h with h | ⟨hd,ha⟩ | h
  · exact theoremB_1 hm hc hs he hy h hv hne
  · exact theoremB_2 (y := y) hm hc hs he hy hd ha hv hne
  · exact theoremB_3 hm hc he hy h hv hne

/-- Corollary 9. Here only the minimal, zero-dimensional comparison
conclusion from [LMW26, Theorem B] is required. -/
theorem corollary9 [MeasurableSpace X] [BorelSpace X]
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (hn : NoInvariantProbability G X)
    {C : Set X} (hc : IsCompact C) (hd : CountableDim C)
    (hv : IsOpen V) (hne : V.Nonempty) : ComparesOn G C V := by
  let : Nonempty X := ⟨hne.choose⟩
  exact local_of_models hm ha hn (minimal_comparison _) hc hd.models hv hne

end Paper8
