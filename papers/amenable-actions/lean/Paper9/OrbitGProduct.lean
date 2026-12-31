import Paper9.OrbitGFinish
import Mathlib.MeasureTheory.Measure.Prod

/-! §9.5. Taking a product with any minimal system having an
invariant probability preserves the failure of condition (B). -/

open Set MeasureTheory Filter
noncomputable section
namespace Paper9.OrbitG.Product
open Embed

variable {G L X Y : Type} [Group G] [Group L] [MulAction G Y] [MulAction L X]

scoped instance : MulAction (G × L) (Y × X) where
  smul g p := (g.1 • p.1, g.2 • p.2)
  one_smul x := Prod.ext (one_smul G x.1) (one_smul L x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

variable [MetricSpace X] [MetricSpace Y] [ContinuousConstSMul G Y] [ContinuousConstSMul L X]

scoped instance : ContinuousConstSMul (G × L) (Y × X) :=
  ⟨fun g => ((continuous_const_smul g.1).comp continuous_fst).prodMk
    ((continuous_const_smul g.2).comp continuous_snd)⟩

omit [ContinuousConstSMul G Y] [ContinuousConstSMul L X] in
theorem minimal (hm : MulAction.IsMinimal G Y) (hn : MulAction.IsMinimal L X) :
    MulAction.IsMinimal (G × L) (Y × X) := by
  constructor
  intro p
  refine ((hm.dense_orbit p.1).prod (hn.dense_orbit p.2)).mono ?_
  rintro ⟨y,x⟩ ⟨⟨g,hg⟩,⟨a,ha⟩⟩
  exact ⟨(g,a),Prod.ext hg ha⟩

variable [MeasurableSpace Y] [MeasurableSpace X] [BorelSpace X] [BorelSpace Y]

theorem fails (ν : Measure Y) [IsProbabilityMeasure ν] [SMulInvariantMeasure G Y ν]
    (h : ¬ Tower.Boundary L X) : ¬ Tower.Boundary (G × L) (Y × X) := by
  intro b
  apply h
  intro μ hp hi l
  have inv : SMulInvariantMeasure (G × L) (Y × X) (ν.prod μ) := by
    constructor
    intro g U m
    exact ((measurePreserving_smul g.1 ν).prod
      (measurePreserving_smul g.2 μ)).measure_preimage m.nullMeasurableSet
  have e := b (ν.prod μ) inferInstance inv (1,l)
  have eq : {p : Y × X | ((1 : G),l) • p = p} =
      Prod.snd ⁻¹' {x : X | l • x = x} := by
    ext p
    change ((1 : G) • p.1,l • p.2) = p ↔ l • p.2 = p.2
    cases p
    simp
  have r (A : Set X) : (Prod.snd ⁻¹' A : Set (Y × X)) = univ ×ˢ A := by ext; simp
  rw [eq,← isOpenMap_snd.preimage_frontier_eq_frontier_preimage continuous_snd,
    r,Measure.prod_prod,measure_univ,one_mul] at e
  exact e

theorem central {A : Type} [CommGroup A] (lf : LocallyFiniteGroup L)
    : LocallyFiniteGroup ((A × L) ⧸ Subgroup.center (A × L)) := by
  let J := (⊤ : Subgroup (A × L))
  let f := (MonoidHom.snd A L).comp J.subtype
  apply (local_ker J f lf).quotient _ (QuotientGroup.mk'_surjective _)
  rintro _ ⟨u,h,rfl⟩
  have e : u.val.2 = 1 := h
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro g
  refine Prod.ext (mul_comm _ _) ?_
  change g.2 * u.val.2 = u.val.2 * g.2
  rw [e,one_mul,mul_one]

omit [MeasurableSpace Y] [MeasurableSpace X] [BorelSpace X] [BorelSpace Y] in
theorem perfect [PerfectSpace X] : PerfectSpace (Y × X) := by
  apply perfectSpace_iff_forall_not_isolated.mpr
  intro x
  by_contra h
  have z : IsOpen ({x} : Set (Y × X)) := (isOpen_singleton_iff_punctured_nhds _).mpr
    (not_neBot.mp h)
  have v := isOpenMap_snd _ z
  rw [image_singleton] at v
  exact infinite_of_mem_nhds x.2 (v.mem_nhds (mem_singleton _)) (finite_singleton _)

end Paper9.OrbitG.Product
