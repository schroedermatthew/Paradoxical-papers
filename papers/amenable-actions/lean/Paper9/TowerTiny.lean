import Paper9.TowerColumns

/-! Every nonempty clopen set contains a clopen set of strictly
positive but uniformly arbitrarily small invariant mass. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Nonempty X]

variable [MeasurableSpace X] [BorelSpace X] [Countable G] {μ : Measure X}
    [IsProbabilityMeasure μ]

variable [PerfectSpace X]

omit [Nonempty X] in
lemma tiny (hm : MulAction.IsMinimal G X) (a : IsClopen A) (ne : A.Nonempty)
    {η : ℝ} (p : 0 < η) : ∃ Q : Set X, IsClopen Q ∧ Q ⊆ A ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
        0 < μ.real Q ∧ μ.real Q ≤ η := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨n,h⟩ := exists_nat_gt (1 / η)
  have pos : (0 : ℝ) < n := (one_div_pos.mpr p).trans h
  have inf : (MulAction.orbit G x).Infinite := by
    intro fin
    exact infinite_of_mem_nhds x univ_mem
      (fin.subset (fun y _ => fin.isClosed.closure_subset ((hm.dense_orbit x) y)))
  let e := inf.natEmbedding
  choose g hg using fun i : Fin n => (e i.val).property
  have inj : Function.Injective fun i => g i • x :=
    fun i j q => Fin.ext (e.injective (Subtype.ext ((hg i).symm.trans (q.trans (hg j)))))
  have sep (i j : Fin n) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ x ∈ V ∧
      ∀ z ∈ U, ∀ w ∈ V, g i • z = g j • w → i = j := by
    by_cases t : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun _ _ _ _ _ => t⟩
    obtain ⟨L,R,l,r,u,v,d⟩ := t2_separation (show g i • x ≠ g j • x from fun a => t (inj a))
    exact ⟨_,_,l.preimage (continuous_const_smul (g i)),r.preimage (continuous_const_smul (g j)),
      u,v,fun a y b z q => (Set.disjoint_left.mp d (show g j • b ∈ L from q ▸ (show g i • a ∈ L from y)) z).elim⟩
  choose U V o u m v r using sep
  have all : ∀ᶠ z in 𝓝 x, z ∈ A ∧ ∀ i j, z ∈ U i j ∧ z ∈ V i j :=
    (eventually_mem_set.mpr (a.isOpen.mem_nhds hx)).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (eventually_mem_set.mpr ((o i j).mem_nhds (m i j))).and
          (eventually_mem_set.mpr ((u i j).mem_nhds (v i j))))
  obtain ⟨Q,⟨c,w⟩,d⟩ := (nhds_basis_isClopen x).mem_iff.mp all
  refine ⟨Q,c,fun _ hy => (d hy).1,?_⟩
  intro μ hp hi
  constructor
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro zero
    have null : μ univ = 0 := by
      rw [← IsOpen.iUnion_preimage_smul G c.isOpen ⟨x,w⟩]
      exact measure_iUnion_null fun g => (measure_preimage_smul _ g _).trans zero
    exact one_ne_zero (measure_univ.symm.trans null)
  let f (i : Fin n) := (fun z => (g i)⁻¹ • z) ⁻¹' Q
  have dj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint f := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro z a b
    exact ne (r i j _ ((d a).2 i j).1 _ ((d b).2 i j).2 (by rw [smul_inv_smul,smul_inv_smul]))
  have q := measureReal_biUnion_finset (μ := μ) dj
    (fun i _ => (c.preimage (continuous_const_smul (g i)⁻¹)).isOpen.measurableSet)
  have mass (i : Fin n) : μ.real (f i) = μ.real Q :=
    congrArg ENNReal.toReal (measure_preimage_smul μ (g i)⁻¹ Q)
  simp only [mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  have t : n * μ.real Q ≤ 1 := q.symm.le.trans measureReal_le_one
  exact le_of_mul_le_mul_left (t.trans ((div_lt_iff₀ p).mp h).le) pos

end Paper9.Tower
