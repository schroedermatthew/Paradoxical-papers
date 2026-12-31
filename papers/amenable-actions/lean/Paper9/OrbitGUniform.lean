import Paper9.OrbitGAttach
import Paper9.OrbitGCompare
import Paper9.OrbitGFinite
import Paper9.OrbitGExceptional

/-! Lemma 29, Proposition 31 and Corollary 32 using precisely
the quotient capture and clopen comparison inputs. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Tower Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]


def Comparison (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X] :=
  ∀ A B : Set X, IsClopen A → IsClopen B →
    (∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ A < μ B) →
      ∃ f, Packing G A B f

variable [Countable G] [Nonempty X]

theorem lemma29 (cap : Capture G X) (cmp : Comparison G X) (free : FreeAE G X) :
    TowerApprox G X := by
  cases finite_or_infinite G with
  | inl f =>
    let : Finite G := f
    exact finite_approx free
  | inr inf =>
    let : Infinite G := inf
    intro I n pos
    obtain ⟨R,C,h,hc,bound,clear⟩ := capture cap free I (2*n) (tol_pos pos)
    obtain ⟨A,B,L⟩ := pool h.tower hc pos clear
    obtain ⟨f,p⟩ := cmp A B L.ca L.cb (fun μ hp hi =>
      pool_compare pos h hc L μ hp hi (bound μ hp hi))
    exact ⟨_,attach h p,attach_uniform h p L clear⟩

variable {Q Y : Type} [Group Q] [Countable Q] [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [MulAction Q Y] [ContinuousConstSMul Q Y] [CompactSpace Y]
  [TotallyDisconnectedSpace Y] [Nonempty Y] {D N : Subgroup G}

omit [Countable G] [CompactSpace X] [Nonempty X] [TotallyDisconnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
theorem approximation (P : Projection D N X Q Y) (fin : (N : Set G).Finite) (le : N ≤ D)
    (cap : Capture Q Y) (cmp : Comparison Q Y) (free : FreeAE Q Y) : Approx X D N :=
  P.approx fin le (lemma29 cap cmp free)

end Paper9.OrbitG
