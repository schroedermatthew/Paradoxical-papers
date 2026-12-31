import Paper9.AFConverseAbsorb
import Paper9.TowerFinal
import Paper9.MeanCyclic
import Mathlib.Topology.Metrizable.Urysohn

/-! §4 converse. The marker coding of a minimal homeomorphism
embeds its orbit relation in eventual equality. Its cyclic action
has empty fixed-set boundaries, so §7 gives the thin exceptional
set to which AF absorption applies. -/

open Set TopologicalSpace MeasureTheory
namespace Paper9
open Absorb Tower Embed

lemma Tower.boundary_comm {G X : Type} [CommGroup G] [MetricSpace X]
    [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hm : MulAction.IsMinimal G X) : Boundary G X := by
  intro μ _ _ g
  let C := {x : X | g • x = x}
  have c : IsClopen C := by
    rcases C.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h]
      exact isClopen_empty
    have sub : MulAction.orbit G x ⊆ C := by
      rintro _ ⟨k,rfl⟩
      change g • k • x = k • x
      rw [← mul_smul,mul_comm,mul_smul,show g • x = x from hx]
    have cl : IsClosed C := isClosed_eq (continuous_const_smul g) continuous_id
    have eq : C = univ := eq_univ_of_forall fun y =>
      (closure_minimal sub cl) ((hm.dense_orbit x) y)
    rw [eq]
    exact isClopen_univ
  change μ (frontier C) = 0
  rw [c.frontier_eq,measure_empty]

/-- The AF conclusion implicit in the reverse direction of Theorem E. -/
theorem isAF_of_embeds {G X : Type} [Group G] [Countable G] [MetricSpace X]
    [CompactSpace X] [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    (hm : MulAction.IsMinimal G X) (b : Boundary G X) (am : Amenable G)
    (emb : EmbedsE0 (Orbit G (X := X))) : IsAF (Orbit G (X := X)) := by
  have cap := lemma17 am b
  obtain ⟨R,hr,sub,_,C,c,t,s⟩ := proposition20 hm b cap (smoothing am hm cap)
  obtain ⟨f,cf,fi,red⟩ := emb
  apply absorption_af hr (orbit_eqv G) (fun _ _ => sub _ _) c t s
  exact ⟨fun z : C => f z,cf.comp continuous_subtypeVal,fi.comp Subtype.val_injective,
    fun _ _ => red _ _⟩

/-- A minimal Cantor homeomorphism has an AF orbit relation. -/
theorem singleHomeomorphism_isAF {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [PerfectSpace X] [Nonempty X] {E : X → X → Prop}
    (hd : ∀ x, Dense {y | E x y}) (h : SingleHomeomorphism E) : IsAF E := by
  have emb := homeomorphism_embeds h hd
  obtain ⟨t,ht⟩ := h
  let : MetricSpace X := metrizableSpaceMetric X
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MulAction (Multiplicative ℤ) X := MulAction.compHom X (zpowersHom _ t)
  let : ContinuousConstSMul (Multiplicative ℤ) X := ⟨fun j => (t ^ j.toAdd).continuous⟩
  have : Countable (Multiplicative ℤ) := Countable.of_equiv _ Multiplicative.ofAdd
  have er : E = Orbit (Multiplicative ℤ) (X := X) := by
    funext x y
    rw [propext (ht x y)]
    exact propext ⟨fun ⟨j,hj⟩ => ⟨Multiplicative.ofAdd j,hj⟩,fun ⟨j,hj⟩ => ⟨j.toAdd,hj⟩⟩
  rw [er] at hd emb ⊢
  have hm : MulAction.IsMinimal (Multiplicative ℤ) X := ⟨hd⟩
  exact isAF_of_embeds hm (boundary_comm hm) Amenable.cyclic emb

end Paper9
