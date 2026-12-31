import Paper9.EmbedTheoremF
import Paper9.TowerDefs

/-! §8.5, Lemma 28. A positive-mass stabilizer has a finite
conjugacy orbit. For such a subgroup the complement of the union
of the frontiers of the common fixed sets of its conjugates is
open and dense. Every orbit meets it, which makes the common fixed
set a neighborhood at each of its points. -/

open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace Paper9
namespace Embed

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

def fixedGroup (H : Subgroup G) : Set X := {x | H ≤ MulAction.stabilizer G x}

theorem fixed_closed (H : Subgroup G) : IsClosed (fixedGroup H (X := X)) := by
  have e : fixedGroup H = ⋂ g : H, {x : X | g.val • x = x} := by
    ext x
    rw [mem_iInter]
    exact ⟨fun h g => h g.property,fun h g hg => h ⟨g,hg⟩⟩
  rw [e]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_const_smul _) continuous_id

theorem dense_off {C : Set X} (h : IsClosed C) : Dense (frontier C)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hu ne
  by_cases e : U ⊆ C
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun a => a.2 (interior_maximal e hu hx)⟩
  obtain ⟨x,hx,hc⟩ := not_subset.mp e
  exact ⟨x,hx,fun a => hc (h.closure_subset a.1)⟩

def conjugates (H : Subgroup G) := Set.range (fun g : G => MulAut.conj g • H)

theorem fixed_open [CompactSpace X] (hm : MulAction.IsMinimal G X)
    (H : Subgroup G) (fin : (conjugates H).Finite) :
    IsOpen (fixedGroup H (X := X)) := by
  have : Finite (↥(conjugates H)) := fin.to_subtype
  let F := fun K : ↥(conjugates H) => (frontier (fixedGroup K.val (X := X)))ᶜ
  have o (K) : IsOpen (F K) := isClosed_frontier.isOpen_compl
  have d : Dense (⋂ K, F K) := dense_iInter_of_isOpen o fun _ => dense_off (fixed_closed _)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have : Nonempty X := ⟨x⟩
  obtain ⟨_,⟨g,rfl⟩,h⟩ := (hm.dense_orbit x).exists_mem_open (isOpen_iInter_of_finite o) d.nonempty
  let K := MulAut.conj g • H
  have e (y : X) : g • y ∈ fixedGroup K ↔ y ∈ fixedGroup H := by
    have m : MulAction.stabilizer G (g • y) = MulAut.conj g • MulAction.stabilizer G y :=
      MulAction.stabilizer_smul_eq_stabilizer_map_conj g y
    change K ≤ _ ↔ _
    rw [m]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff
  have a : g • x ∉ frontier (fixedGroup K) := mem_iInter.mp h ⟨_,mem_range_self g⟩
  have b : g • x ∈ interior (fixedGroup K) :=
    Classical.byContradiction fun n => a ⟨subset_closure ((e x).mpr hx),n⟩
  exact ((continuous_const_smul g).continuousAt.eventually
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp b))).mono fun y hy => (e y).mp hy

variable [MeasurableSpace X] [BorelSpace X] [Countable G]

def level (H : Subgroup G) : Set X := {x | MulAction.stabilizer G x = H}

theorem level_meas (H : Subgroup G) : MeasurableSet (level H (X := X)) := by
  have eq : level H = ⋂ g : G, {x : X | g • x = x ↔ g ∈ H} := by
    ext x
    rw [mem_iInter]
    exact ⟨fun e g => MulAction.mem_stabilizer_iff.symm.trans
      (by rw [show MulAction.stabilizer G x = H from e]),fun h => Subgroup.ext h⟩
  rw [eq]
  apply MeasurableSet.iInter
  intro g
  have h : MeasurableSet {x : X | g • x = x} := (isClosed_eq (continuous_const_smul g) (continuous_id (X := X))).measurableSet
  by_cases hg : g ∈ H
  · simpa only [hg,iff_true] using h
  simp only [hg,iff_false]
  exact h.compl

theorem level_null (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (H : Subgroup G) (inf : ¬(conjugates H).Finite) : μ (level H) = 0 := by
  have : Infinite (↥(conjugates H)) := not_finite_iff_infinite.mp
    (fun e => inf (Set.finite_coe_iff.mp e))
  let f := Infinite.natEmbedding (↥(conjugates H))
  have eq (i : ℕ) : μ (level (f i).val) = μ (level H) := by
    obtain ⟨g,hg⟩ := (f i).property
    have a : (fun x : X => g • x) ⁻¹' (level (f i).val) = level H := by
      ext x
      have e : MulAction.stabilizer G (g • x) = MulAut.conj g • MulAction.stabilizer G x :=
        MulAction.stabilizer_smul_eq_stabilizer_map_conj g x
      change MulAction.stabilizer G (g • x) = (f i).val ↔ MulAction.stabilizer G x = H
      rw [e,← hg]
      exact (MulAction.injective (MulAut.conj g)).eq_iff
    rw [← a,SMulInvariantMeasure.measure_preimage_smul g (level_meas _)]
  have dis : Pairwise (Function.onFun Disjoint (fun i => level (f i).val (X := X))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x a b =>
      hij (f.injective (Subtype.ext (Eq.trans (Eq.symm (show MulAction.stabilizer G x = (f i).val from a)) b)))
  by_contra h
  have a := measure_iUnion (μ := μ) dis (fun _ => level_meas _)
  simp_rw [eq] at a
  rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at a
  exact measure_ne_top _ _ a

end Embed

open Embed

theorem lemma28 {G X : Type} [Group G] [Countable G] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hm : MulAction.IsMinimal G X) (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable) :
    Tower.Boundary G X := by
  intro μ hp hi g
  let S := {H ∈ Set.range (MulAction.stabilizer G (α := X)) | ¬(conjugates H).Finite}
  have c : S.Countable := cs.mono (fun _ h => h.1)
  have m : μ (⋃ H ∈ S, level H) = 0 :=
    (measure_biUnion_null_iff c).mpr fun H h => level_null μ H h.2
  apply measure_mono_null _ m
  intro x hx
  let H := MulAction.stabilizer G x
  refine mem_iUnion₂.mpr ⟨H,⟨mem_range_self x,?_⟩,rfl⟩
  intro e
  have hg : g ∈ H := (isClosed_eq (continuous_const_smul g) continuous_id).closure_subset hx.1
  have sub : fixedGroup H ⊆ {z : X | g • z = z} := fun y hy => hy hg
  exact hx.2 (interior_maximal sub (fixed_open hm H e) (show H ≤ H from le_rfl))

end Paper9
