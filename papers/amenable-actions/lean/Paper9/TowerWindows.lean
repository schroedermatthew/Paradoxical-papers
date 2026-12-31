import Paper9.TowerEmpirical

/-! §7.2. Strict comparison against invariant probabilities
forces a uniform strict inequality in one finite group window. -/

open Set MeasureTheory Topology Filter TopologicalSpace
open scoped Classical Pointwise
namespace Paper9.Tower
variable {G X : Type} [Group G] [Countable G] [MulAction G X]
    [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    {A B : Set X}

omit [TotallyDisconnectedSpace X] [CompactSpace X] in
lemma clopen_limit {f : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (t : Tendsto f atTop (𝓝 μ)) (a : IsClopen A) :
    Tendsto (fun n => (f n : Measure X).real A) atTop (𝓝 ((μ : Measure X).real A)) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' t
      (E := A) (by rw [a.frontier_eq,measure_empty]))

omit [Countable G] in
lemma invariant_limit {f : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {d : ℕ → ℝ} (t : Tendsto f atTop (𝓝 μ)) (e : Tendsto d atTop (𝓝 0))
    (h : ∀ g : G, ∀ U : Set X, IsClopen U → ∀ᶠ i in atTop,
      (f i : Measure X).real ((fun z => g • z) ⁻¹' U) ≤ (f i : Measure X).real U + d i) :
    SMulInvariantMeasure G X (μ : Measure X) := by
  let ν := (μ : Measure X)
  have le (g : G) (U : Set X) (c : IsClopen U) :
      ν.real ((fun z => g • z) ⁻¹' U) ≤ ν.real U := by
    have r := le_of_tendsto_of_tendsto (clopen_limit t (c.preimage (continuous_const_smul g)))
      ((clopen_limit t c).add e) (h g U c)
    rwa [add_zero] at r
  constructor
  intro g U hu
  have eq (B : Set X) (c : IsClopen B) : ν ((fun z => g • z) ⁻¹' B) = ν B := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine le_antisymm (le g B c) ?_
    have r := le g⁻¹ _ (c.preimage (continuous_const_smul g))
    have q : (fun z => g⁻¹ • z) ⁻¹' ((fun z => g • z) ⁻¹' B) = B := by
      ext x
      simp only [mem_preimage,smul_inv_smul]
    rwa [q] at r
  have push : ν.map (fun z => g • z) = ν := by
    apply Measure.ext_of_generateFrom_of_iUnion {s | IsClopen s} (fun _ => univ)
      (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    · exact fun _ a _ b _ => IsClopen.inter a b
    · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩
    · exact fun _ => isClopen_univ
    · exact fun _ => measure_ne_top _ _
    · intro s hs
      rw [Measure.map_apply (continuous_const_smul _).measurable
        (show IsClopen s from hs).isOpen.measurableSet]
      exact eq s hs
  exact (Measure.map_apply (continuous_const_smul _).measurable hu).symm.trans
    (congrArg (fun ρ : Measure X => ρ U) push)

lemma strict_window (am : Amenable G) (a : IsClopen A) (b : IsClopen B)
    (h : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      μ.real A < μ.real B) :
    ∃ F : Finset G, F.Nonempty ∧ ∀ x, (hits F x A).ncard < (hits F x B).ncard := by
  by_contra! no
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  obtain ⟨p,hp⟩ := (countable_univ (α := G)).exists_eq_range univ_nonempty
  let T (i : ℕ) := insert (1 : G) ((Finset.range (i+1)).image p)
  have one (i) : 1 ∈ T i := Finset.mem_insert_self _ _
  let d (i : ℕ) := 1 / ((i : ℝ) + 1)
  have pos (i) : 0 < d i := by unfold d; positivity
  choose F ne lt using fun i => am _ (one i) _ (pos i)
  choose x bad using fun i => no (F i) (ne i)
  let f (i) := empirical (ne i) (x i)
  obtain ⟨μ,u,hu,lim⟩ := CompactSpace.tendsto_subseq f
  have de : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have inv : SMulInvariantMeasure G X (μ : Measure X) := by
    apply invariant_limit lim (de.comp hu.tendsto_atTop)
    intro g U c
    obtain ⟨n,rfl⟩ := show g ∈ range p by rw [← hp]; exact mem_univ _
    filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
    exact shift_mass (ne (u i)) (x (u i)) c (one (u i)) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))) (lt _)
  apply (h μ inferInstance inv).not_ge
  apply le_of_tendsto_of_tendsto (clopen_limit lim b) (clopen_limit lim a)
  apply Eventually.of_forall
  intro i
  change (empirical (ne (u i)) (x (u i)) : Measure X).real B ≤
    (empirical (ne (u i)) (x (u i)) : Measure X).real A
  rw [empirical_mass _ _ b.isOpen.measurableSet,empirical_mass _ _ a.isOpen.measurableSet]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bad _)) (Nat.cast_nonneg _)

end Paper9.Tower
