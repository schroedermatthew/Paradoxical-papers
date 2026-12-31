import Paper9.TowerFinal
import Paper9.OrbitGStabilizer
import Paper9.EmbedTheoremF

/-! §§7 and 9. Supply both uniform tower estimates and the
countability of a virtually polycyclic group. -/
open Set MeasureTheory Filter
namespace Paper9
open Absorb Embed Tower
variable {G X : Type} [MetricSpace X] [MeasurableSpace X] [Group G] [MulAction G X]
    [BorelSpace X] [ContinuousConstSMul G X]

theorem lemma33c' (p : VirtuallyPolycyclic G) {μ : Measure X}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (fin : ∀ᵐ x ∂μ, (MulAction.stabilizer G x : Set G).Finite)
    {g : G} (ng : g ∉ OrbitG.radical G) :
    μ {x : X | OrbitG.Orb (OrbitG.radical G) x (g • x)} = 0 := by
  have := p.countable_group
  exact OrbitG.lemma33c fin ng

variable [CompactSpace X] [TotallyDisconnectedSpace X]

theorem lemma18' (a : Amenable G) (b : Boundary G X) {R : X → X → Prop}
    (hr : GTower G R) (F : Finset G) {δ : ℝ} (pos : 0 < δ) :
    ∃ S : X → X → Prop, GTower G S ∧ R ≤ S ∧ Miss S F δ := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨R,hr,le_rfl,?_⟩
    intro μ hp _
    simp [Set.eq_empty_of_isEmpty,ENNReal.ofReal_pos.mpr pos]
  | inr h => exact lemma18 (lemma17 a b) hr F pos

theorem proposition20' [Countable G] [Nonempty X] [PerfectSpace X]
    (a : Amenable G) (hm : MulAction.IsMinimal G X) (b : Boundary G X) :
    ∃ R : X → X → Prop, MinimalAF R ∧ R ≤ Orbit G ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ →
        (Invariant R μ ↔ SMulInvariantMeasure G X μ)) ∧
      ∃ C, IsClosed C ∧ Thin R C ∧ Supported (Orbit G) R C := by
  have c := lemma17 a b
  exact proposition20 hm b c (smoothing a hm c)

end Paper9
