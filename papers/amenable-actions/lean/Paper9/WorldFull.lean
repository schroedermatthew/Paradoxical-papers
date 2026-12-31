import Paper9.WorldTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Connected.TotallyDisconnected
import Paper9.CutDefs

/-! Uniqueness of the invariant probability. On any one clopen test
every translation has exactly the effect of some finite change. The
normalized Haar probability is invariant also under all shifts. -/
open Set TopologicalSpace MeasureTheory Measure
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase

def OnlyOne (H Y : Type) [Group H] [MulAction H Y] [MeasurableSpace Y] :=
  ∃! μ : Measure Y, IsProbabilityMeasure μ ∧ SMulInvariantMeasure H Y μ

variable {G K : Type} [Group G] [Group K] [TopologicalSpace K] [DiscreteTopology K] [Finite K]

lemma finite_test (a : Space G K) {S : Set (Space G K)} (h : IsClopen S) :
    ∃ b : Lamp G K, ((a * ·) ⁻¹' S) = ((b • ·) ⁻¹' S) := by
  let W := {p : Space G K × Space G K | (p.1 * p.2 ∈ S) = (a * p.2 ∈ S)}
  have o : IsOpen W :=
    (Cut.closed_test (((Cut.test h).comp_continuous (continuous_fst.mul continuous_snd)).comp₂
      ((Cut.test h).comp_continuous (continuous_const.mul continuous_snd)) Eq)).2
  have c : {a} ×ˢ (univ : Set (Space G K)) ⊆ W := by
    rintro ⟨_,_⟩ ⟨rfl,_⟩
    rfl
  obtain ⟨U,V,u,_,m,n,t⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ o c
  obtain ⟨b,hb,hx⟩ := hit (1 : Space G K) u ⟨_,m (mem_singleton a)⟩
  refine ⟨b,Set.ext fun x => ?_⟩
  have eq : ((b • (1 : Space G K)) * x ∈ S) = (a*x ∈ S) :=
    @t (b • (1 : Space G K), x) ⟨hx,n (mem_univ x)⟩
  have e : (b • (1 : Space G K)) * x = b • x := by
    funext i
    simp [Lamp.act,hb]
  rw [e] at eq
  exact iff_of_eq eq.symm

variable [Countable G] [MeasurableSpace (Space G K)] [BorelSpace (Space G K)]

theorem full_invariant (μ : Measure (Space G K)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (Lamp G K) (Space G K) μ] : μ.IsMulLeftInvariant := by
  constructor
  intro a
  refine Measure.ext_of_generateFrom_of_iUnion {S | IsClopen S} (fun _ => univ)
    (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    (fun _ hs _ ht _ => IsClopen.inter hs ht) (iUnion_const _) (fun _ => isClopen_univ)
    (fun _ => measure_ne_top _ _) ?_
  intro S h
  obtain ⟨b,e⟩ := finite_test a h
  have m := (show IsClopen S from h).2.measurableSet
  rw [Measure.map_apply (show Measurable (fun x => a * x) from measurable_const.mul measurable_id) m,e]
  exact SMulInvariantMeasure.measure_preimage_smul b m

end Paper9.UniversalCase
