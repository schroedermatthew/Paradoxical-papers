import Paper9.WorldHaar
import Paper9.WorldFree
import Paper9.WorldTails
import Paper9.TowerCriterion
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! §10. The forward implication of Theorem H and the consequence
for Borel actions. The reverse direction uses Theorem E. -/
open Set TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase
open Embed Tower Absorb

def One :=
  ∀ (G X : Type) [Group G] [Countable G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X], Amenable G → MulAction.IsMinimal G X →
    OnlyOne G X → FreeAE G X → SingleHomeomorphism (Orbit G (X := X))

def Two :=
  ∀ (G X : Type) [Group G] [Countable G] [TopologicalSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X],
    Amenable G → EmbedsE0 (Orbit G (X := X))

theorem special (a : One) {G K : Type} [Group G] [Countable G] [Group K] [Finite K]
    [Nontrivial K] [TopologicalSpace K] [DiscreteTopology K] (h : Amenable G) :
    EmbedsE0 (Orbit (Lamp G K) (X := Space G K)) := by
  let : MetricSpace (Space G K) := metrizableSpaceMetric _
  let : MeasurableSpace (Space G K) := borel _
  have : BorelSpace (Space G K) := ⟨rfl⟩
  have : PerfectSpace (Space G K) := perfect
  exact theoremE_forward minimal (a _ _ (Lamp.amenable h) minimal unique free)

abbrev Bit := Multiplicative (ZMod 2)

theorem forward (a : One) : Two := by
  intro G X _ _ _ _ _ _ _ _ h
  let : TopologicalSpace Bit := ⊥
  let : DiscreteTopology Bit := ⟨rfl⟩
  obtain ⟨f,c,i,r⟩ := special (K := Bit) a h
  obtain ⟨d,cd,id⟩ := columns (X := X) (K := Bit)
  exact ⟨f ∘ encode G d,c.comp (cont cd),i.comp (injective _ id),
    fun x y => (reduces id x y).trans (r _ _)⟩

theorem borel (a : Two) : Weiss := by
  intro G X _ _ _ _ _ _ h
  let : TopologicalSpace Bit := ⊥
  let : DiscreteTopology Bit := ⟨rfl⟩
  let : MeasurableSpace Bit := ⊤
  have : DiscreteMeasurableSpace Bit := ⟨fun _ => trivial⟩
  have : BorelSpace Bit := ⟨(borel_eq_top_of_discrete).symm⟩
  obtain ⟨f,c,i,r⟩ := a (Lamp G Bit) (Space G Bit) (Lamp.amenable h)
  obtain ⟨b,mb,ib⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨q,iq⟩ := bit_inj Bit
  let d (x : X) (n : ℕ) := q (b x n)
  have md : Measurable d := Measurable.of_eval fun n =>
    (measurable_of_countable q).comp ((measurable_pi_apply n).comp mb)
  have id : Function.Injective d := fun _ _ e => ib (funext fun n => iq (congrFun e n))
  exact tails (c.measurable.comp (meas (G := G) md)) (i.comp (injective _ id))
    (fun x y => (reduces id x y).trans (r _ _))

end Paper9.UniversalCase
