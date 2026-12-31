import Paper9.OrbitGColors

/-! Turn an exceptional set of uniformly small measure into
a clopen one while preserving the strict bound. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Tower Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]


def FreeAE (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X] :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    ∀ g : G, g ≠ 1 → μ {x | g • x = x} = 0

theorem compact_inv (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] :
    IsCompact {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} := by
  let f (g : G) (x : X) := g • x
  have eq : {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} =
      ⋂ g : G, {μ : ProbabilityMeasure X | μ.map (f g) = μ} := by
    ext μ
    constructor
    · intro h
      have : SMulInvariantMeasure G X (μ : Measure X) := h
      refine mem_iInter.mpr fun g => Subtype.ext (show Measure.map (f g) (μ : Measure X) =
        (μ : Measure X) from ?_)
      ext U hu
      rw [Measure.map_apply (continuous_const_smul g).measurable hu]
      exact measure_preimage_smul _ _ _
    · intro h
      constructor
      intro g U hu
      have m : μ.map (f g) = μ := mem_iInter.mp h g
      exact (Measure.map_apply (μ := (μ : Measure X))
        (continuous_const_smul g).measurable hu).symm.trans
          (congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) U) m)
  rw [eq]
  exact (isClosed_iInter fun g => isClosed_eq
    (ProbabilityMeasure.continuous_map (continuous_const_smul g)) continuous_id).isCompact

theorem enlarge (G : Type) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    {C : Set X} (hc : IsClosed C) {r : ℝ≥0∞}
    (bound : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ C < r) :
    ∃ U, IsClopen U ∧ C ⊆ U ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ U < r := by
  let I := {U : Set X // IsClopen U ∧ C ⊆ U}
  let : Nonempty I := ⟨⟨univ,isClopen_univ,subset_univ _⟩⟩
  let V (U : I) := {μ : ProbabilityMeasure X | (μ : Measure X) U.val < r}
  have o (U : I) : IsOpen (V U) := by
    rw [isOpen_iff_mem_nhds]
    intro μ hm
    exact eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) U.property.1.1).trans_lt hm)
  have directed : Directed (· ⊆ ·) V := by
    intro A B
    exact ⟨⟨A.val ∩ B.val,A.property.1.inter B.property.1,subset_inter A.property.2 B.property.2⟩,
      fun _ h => (measure_mono inter_subset_left).trans_lt h,
      fun _ h => (measure_mono inter_subset_right).trans_lt h⟩
  have cover : {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} ⊆ ⋃ i, V i := by
    intro μ hm
    obtain ⟨W,cw,ow,mw⟩ := C.exists_isOpen_lt_of_lt r (bound μ inferInstance hm)
    obtain ⟨U,hu,cu,uw⟩ := exists_clopen_of_closed_subset_open hc ow cw
    exact mem_iUnion.mpr ⟨⟨U,hu,cu⟩,(measure_mono uw).trans_lt mw⟩
  obtain ⟨U,hU⟩ := (compact_inv G X).elim_directed_cover V o cover directed
  exact ⟨U.val,U.property.1,U.property.2,fun μ hp hi => hU (show
    (⟨μ,hp⟩ : ProbabilityMeasure X) ∈ _ from hi)⟩

end Paper9.OrbitG
