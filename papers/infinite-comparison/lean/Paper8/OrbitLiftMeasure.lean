import Paper8.OrbitCharts
import Paper8.OrbitLiftSum

/-! §7.2. Absence of an invariant probability descends to an open equivariant
factor with constant finite fiber size. -/

namespace Paper8
variable {G Q X Y : Type} [Group G] [Group Q]
    [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MulAction G X] [MulAction Q Y] [ContinuousConstSMul G X] [ContinuousConstSMul Q Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- §7.2. The fiber sum is continuous by the local covering charts. -/
theorem noInvariant_finite_factor (π : G →* Q) {ρ : X → Y} {b : ℕ}
    (hc : Continuous ρ) (ho : IsOpenMap ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x)
    (fib : Y → Finset X) (mem : ∀ y x, x ∈ fib y ↔ ρ x = y)
    (card : ∀ y, (fib y).card = b)
    (hn : NoInvariantProbability G X) : NoInvariantProbability Q Y := by
  let : CompactSpace Y := hs.compactSpace hc
  exact noInvariant_of_continuous_fiber_sums π hs he fib mem
    (continuous_fiber_sum hc ho hs fib mem card) hn

end Paper8
