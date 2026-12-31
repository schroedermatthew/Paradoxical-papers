import Paper9.AFFlipMeasure
import Paper9.AFFlipPieces

/-! The example after Theorem D. A countable locally finite minimal
Cantor action violates (B), even though a free subgroup already
generates exactly the same orbit relation. -/

open Set MeasureTheory Topology Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.AFFlip

theorem perfect_prod : PerfectSpace X := by
  refine ⟨preperfect_iff_nhds.mpr ?_⟩
  intro x _ U h
  let j : A → X := fun a => (a,x.2)
  have l : Continuous j := continuous_id.prodMk continuous_const
  have m : j ⁻¹' U ∈ 𝓝 x.1 := l.continuousAt h
  obtain ⟨p⟩ := perfect
  obtain ⟨y,⟨hy,_⟩,e⟩ := preperfect_iff_nhds.mp p
    x.1 (mem_univ _) _ m
  exact ⟨j y,⟨hy,mem_univ _⟩,fun eq => e (congrArg Prod.fst eq)⟩

theorem witness :
    ∃ g : Skew, ∃ F : Set A, IsClosed F ∧ interior F = ∅ ∧ prob F ≠ 0 ∧
      {x : X | g • x = x} = F ×ˢ univ ∧
      frontier {x : X | g • x = x} = F ×ˢ univ ∧
      (prob.prod prob) (frontier {x : X | g • x = x}) ≠ 0 := by
  obtain ⟨U,o,d,w⟩ := positive
  obtain ⟨V,c,i,e⟩ := pieces o d
  let g := flip V c i
  have f : {x : X | g • x = x} = Prod.fst ⁻¹' Uᶜ := by rw [fixed V c i,e]
  have eq : Prod.fst ⁻¹' Uᶜ = Uᶜ ×ˢ (univ : Set A) := by ext; simp
  have b : frontier {x : X | g • x = x} = Uᶜ ×ˢ univ := by
    rw [f,(o.isClosed_compl.preimage continuous_fst).frontier_eq,
      ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
      d.interior_compl,preimage_empty,sdiff_empty,eq]
  refine ⟨g,Uᶜ,o.isClosed_compl,d.interior_compl,w,f.trans eq,b,?_⟩
  rw [b,Measure.prod_prod,measure_univ,mul_one]
  exact w

theorem example4 :
    ∃ (G Y : Type) (_ : Group G) (_ : Countable G)
      (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : PerfectSpace Y)
      (_ : TotallyDisconnectedSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
      LocallyFiniteGroup G ∧ MulAction.IsMinimal G Y ∧ ¬ Tower.Boundary G Y ∧
        ∃ H : Subgroup G, Embed.Free H Y ∧ Embed.Orbit H (X := Y) = Embed.Orbit G := by
  obtain ⟨g,_,_,_,_,_,_,w⟩ := witness
  let : MetricSpace X := metrizableSpaceMetric X
  have c : ContinuousConstSMul (generated g) X := ⟨fun u => continuous_const_smul u.val⟩
  refine ⟨generated g,X,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,perfect_prod,inferInstance,inferInstance,inferInstance,inferInstance,c,
    locally_finite _,minimal g,?_,same_free g⟩
  intro h
  let u : generated g := ⟨g,Subgroup.subset_closure (mem_insert g _)⟩
  exact w (h (prob.prod prob) inferInstance inferInstance u)

end Paper9.AFFlip
