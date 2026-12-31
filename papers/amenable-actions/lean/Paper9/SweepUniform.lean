import Paper9.TowerDefs

/-! Compactness of invariant probability measures gives a
single clopen enlargement of a universally null closed set. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace Paper9.Tower.Sweep

variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

theorem invariant_compact (G X : Type) [Group G] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsCompact {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} := by
  let M (g : G) (μ : ProbabilityMeasure X) := μ.map (fun x : X => g • x)
  have eq : {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} =
      ⋂ g, {μ | M g μ = μ} := by
    ext μ
    rw [mem_iInter]
    constructor
    · intro h g
      have : SMulInvariantMeasure G X (μ : Measure X) := h
      apply Subtype.ext
      change Measure.map (fun x : X => g • x) (μ : Measure X) = _
      ext U hu
      rw [Measure.map_apply (continuous_const_smul g).measurable hu]
      exact measure_preimage_smul _ _ _
    intro h
    constructor
    intro g A ha
    have e : Measure.map (fun x : X => g • x) (μ : Measure X) = (μ : Measure X) :=
      congrArg Subtype.val (show M g μ = μ from h g)
    rw [← Measure.map_apply (continuous_const_smul g).measurable ha,e]
  rw [eq]
  exact (isClosed_iInter fun g =>
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_const_smul g)) continuous_id).isCompact

theorem uniform_null [TotallyDisconnectedSpace X] {Z : Set X} (c : IsClosed Z)
    (n : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ Z = 0)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ U : Set X, IsClopen U ∧ Z ⊆ U ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ.real U < δ := by
  let I := {U : Set X // IsClopen U ∧ Z ⊆ U}
  let : Nonempty I := ⟨⟨univ,isClopen_univ,subset_univ _⟩⟩
  let V (U : I) := {μ : ProbabilityMeasure X | (μ : Measure X) U.val < ENNReal.ofReal δ}
  have o (U : I) : IsOpen (V U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro μ h
    exact eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) U.property.1.1).trans_lt h)
  have d : Directed (· ⊆ ·) V := by
    intro A B
    exact ⟨⟨_,A.property.1.inter B.property.1,subset_inter A.property.2 B.property.2⟩,
      fun _ h => (measure_mono inter_subset_left).trans_lt h,
      fun _ h => (measure_mono inter_subset_right).trans_lt h⟩
  have e : {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} ⊆ ⋃ i, V i := by
    intro μ h
    have a : (μ : Measure X) Z < ENNReal.ofReal δ := by
      rw [n _ inferInstance h]
      exact ENNReal.ofReal_pos.mpr pos
    obtain ⟨W,zw,ow,mw⟩ := Z.exists_isOpen_lt_of_lt _ a
    obtain ⟨U,hu,zu,uw⟩ := exists_clopen_of_closed_subset_open c ow zw
    exact mem_iUnion.mpr ⟨⟨U,hu,zu⟩,(measure_mono uw).trans_lt mw⟩
  obtain ⟨U,hU⟩ := (invariant_compact G X).elim_directed_cover V o e d
  refine ⟨_,U.property.1,U.property.2,fun μ hp hi => ?_⟩
  have hu : μ U.val < ENNReal.ofReal δ :=
    hU (show (⟨μ,hp⟩ : ProbabilityMeasure X) ∈ _ from hi)
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hu

end Paper9.Tower.Sweep
