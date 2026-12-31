import Paper8.FiberEquicontinuous

/-! §7.2. A surjective factor map carries minimality down. If the
factor is infinite, one finite fiber suffices to carry comparison up.
Apply Theorem B(3) after lifting each factor move individually. -/

open Set
namespace Paper8
variable {G Q X Y : Type} [Group G] [Group Q] [MetricSpace X] [MetricSpace Y]
    [MulAction G X] [MulAction Q Y] (π : G →* Q) {ρ : X → Y}

/-- §7.2. A dense orbit upstairs meets the preimage of any nonempty open set. -/
theorem factor_minimal (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x) : MulAction.IsMinimal Q Y := by
  apply (minimal_iff_hits Q Y).mpr
  intro y U hu hn
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨g,hg⟩ := (minimal_iff_hits G X).mp hm x (ρ ⁻¹' U)
    (hu.preimage hc) (hn.preimage hs)
  exact ⟨π g,(he g x) ▸ (show ρ (g • x) ∈ U from hg)⟩

variable [CompactSpace X] [ContinuousConstSMul G X] [Infinite Y] {V : Set X}

/-- The finite fiber is discrete. Equicontinuity on it holds for
every family of maps, including the separated translates of §8.1. -/
theorem lift_comparison_one_fiber (hπ : Function.Surjective π)
    (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x) {y : Y}
    (hf : (ρ ⁻¹' {y}).Finite)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares Q W)
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let : MulAction G Y := MulAction.compHom Y π
  have eqv : ∀ (g : G) x, ρ (g • x) = g • ρ x := he
  have compare (W : Set Y) (hw : IsOpen W) (ne : W.Nonempty) : Compares G W := by
    obtain ⟨I,fi,U,q,op,cov,into,dis⟩ := hy W hw ne
    choose g hg using fun i => hπ (q i)
    refine ⟨I,fi,U,g,op,cov,?_,?_⟩
    · intro i x hx
      change π (g i) • x ∈ W
      rw [hg]
      exact into i x hx
    · intro i j x z hx hz e
      change π (g i) • x = π (g j) • z at e
      rw [hg,hg] at e
      exact dis i j x z hx hz e
  apply theoremB_3 (y := y) hm hc eqv compare _ hv hne
  intro D
  obtain ⟨t,ht⟩ := Fiber.apart_sequence hm hc hs eqv D y
  let : Finite ↥(ρ ⁻¹' ({y} : Set Y)) := finite_coe_iff.mpr hf
  exact ⟨t,ht,equicontinuous_iff_continuous.mpr continuous_of_discreteTopology⟩

/-- §7.2. The finite orbit quotient is an instance. No uniform
bound on the sizes of the fibers is required for this implication. -/
theorem lift_comparison_finite (hπ : Function.Surjective π)
    (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x)
    (hf : ∀ y, (ρ ⁻¹' {y}).Finite)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares Q W)
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  lift_comparison_one_fiber π hπ hm hc hs he (hf (Classical.arbitrary Y)) hy hv hne

end Paper8
