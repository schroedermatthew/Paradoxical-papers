import Paper2.Spectra

/-! Section 9.1. The complement rule for one-sided coverage.
First realize the original offers as a partial matching. Only the loads of
that matching are subtracted, with k available slots on each active edge. -/

noncomputable section
open Classical

namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I}
  {A : Set V} {k d : ℕ} {u : V → PartialInstructions I k}

theorem IsSide.compl (hA : G.IsSide A) : G.IsSide Aᶜ :=
  fun x i hx => not_congr (hA x i hx)

def residualLoad (G : Graph V I) (u : V → PartialInstructions I k) (x : V) (i : I) :=
  G.unitLoad x i * k - partialCounts (u x) i

theorem residualLoad_active (hx : x ∈ G.active i) :
    G.residualLoad u x i = k - partialCounts (u x) i := by
  simp [residualLoad,unitLoad,hx]

theorem Covers.residual_valid (hu : G.Covers A u) : G.Valid (G.residualLoad u) := by
  constructor
  · intro x i hx
    simp [residualLoad,G.valid_unit.off _ _ hx]
  · intro x i hx
    have eq : partialCounts (u (G.turn i x)) i = partialCounts (u x) i :=
      hu.counts_valid.symm x i hx
    simp only [residualLoad,G.valid_unit.symm x i hx,eq]

variable [Fintype I]

theorem partialCounts_total_le (v : PartialInstructions I k) :
    ∑ i, partialCounts v i ≤ k :=
  (Nat.le_add_left _ _).trans_eq (total_partialCounts v)

theorem Covers.residual_sum (hu : G.Covers A u) (hd : G.Regular d) (x : V) :
    (∑ i, G.residualLoad u x i) + (∑ i, partialCounts (u x) i) = d*k := by
  rw [← Finset.sum_add_distrib, ← hd x, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Nat.sub_add_cancel
  by_cases hx : x ∈ G.active i
  · simp only [unitLoad,ite_eq_left hx,one_mul]
    exact (Finset.single_le_sum (f := partialCounts (u x)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (partialCounts_total_le _)
  · exact le_of_eq_of_le (show partialCounts (u x) i = 0 from hu.counts_valid.off x i hx)
      (Nat.zero_le _)

theorem Covers.residual_exact (hu : G.Covers A u) (hd : G.Regular d) (x : V) (hx : x ∈ A) :
    ∑ i, G.residualLoad u x i = (d-1)*k := by
  have eq := hu.residual_sum hd x
  have he : ∑ i, partialCounts (u x) i = k :=
    le_antisymm (partialCounts_total_le _) (hu.capacity.source x hx)
  rw [he] at eq
  rw [Nat.sub_mul,one_mul]
  omega

/-- Residual capacities cover the other side after excess slots are trimmed. -/
theorem Covers.residual_capacity (hu : G.Covers A u) (hd : G.Regular d) :
    G.Capacity Aᶜ (G.residualLoad u) ((d-1)*k) := by
  refine ⟨hu.residual_valid,fun x _ => ?_,fun x hx => ?_⟩
  · have he := hu.residual_sum hd x
    have hb := partialCounts_total_le (u x)
    rw [Nat.sub_mul,one_mul]
    omega
  · exact (hu.residual_exact hd x (by simpa using hx)).le

theorem lc_residualLoad (G : Graph V I) (hu : IsLocallyConstant u) :
    IsLocallyConstant (G.residualLoad u) :=
  G.lc_unit.comp₂ hu (fun f v i => f i * k - partialCounts v i)

/-- Use the first (d-1)k slots at the new source. The numbering and
comparison with the other endpoint are those of the coverage lemma. -/
def reverseCover (G : Graph V I) (d : ℕ) (u : V → PartialInstructions I k) :
    V → PartialInstructions I ((d-1)*k) :=
  Capacity.choose _ ∘ G.nearRows (G.residualLoad u)

theorem Covers.reverseCover (hu : G.Covers A u) (hd : G.Regular d) (hA : G.IsSide A) :
    G.Covers Aᶜ (G.reverseCover d u) :=
  (hu.residual_capacity hd).covers hA.compl

theorem lc_reverseCover (G : Graph V I) (d : ℕ) (hu : IsLocallyConstant u) :
    IsLocallyConstant (G.reverseCover d u) :=
  (G.nearRows_lc (G.lc_residualLoad hu)).comp _

theorem clopenCoverage_complement (hd : G.Regular d) (hA : G.IsSide A)
    (hk : k ∈ G.clopenCoverage A) : (d-1)*k ∈ G.clopenCoverage Aᶜ := by
  obtain ⟨v,hv,lv⟩ := (offers_iff_covers hA k).mp hk
  exact (offers_iff_covers hA.compl _).mpr
    ⟨_, hv.reverseCover hd hA, G.lc_reverseCover d lv⟩

theorem cofinite_clopenCoverage [CompactSpace V] (hd : G.Regular d) (hd' : 0 < d)
    (h : ¬ HasInvariantProb G.pairs) (hA : A = G.left ∨ A = G.leftᶜ) :
    (G.clopenCoverage A : Set ℕ)ᶜ.Finite := by
  obtain ⟨N,hN⟩ := eventual_matchings hd hd' h
  apply (Set.finite_Iio N).subset
  intro k hk
  change k < N
  refine lt_of_not_ge fun hle => hk ?_
  rcases hA with rfl | rfl
  · exact (hN k hle).1
  · exact (hN k hle).2.1

variable [MeasurableSpace V] [BorelSpace V]

theorem measurable_residualLoad (G : Graph V I)
    (hu : @Measurable V (PartialInstructions I k) _ ⊤ u) :
    Measurable (G.residualLoad u) := by
  let : MeasurableSpace (PartialInstructions I k) := ⊤
  have hm : Measurable (partialCounts (I := I) (k := k)) := measurable_from_top
  exact (measurable_of_countable (fun p : (I → ℕ) × (I → ℕ) => fun i => p.1 i * k - p.2 i)).comp
    ((BaireOne.of_lc G.lc_unit).measurable.prodMk (hm.comp hu))

theorem measurable_reverseCover (G : Graph V I) (d : ℕ)
    (hu : @Measurable V (PartialInstructions I k) _ ⊤ u) :
    @Measurable V (PartialInstructions I ((d-1)*k)) _ ⊤ (G.reverseCover d u) := by
  let : MeasurableSpace (PartialInstructions I ((d-1)*k)) := ⊤
  exact (measurable_of_countable (Capacity.choose _)).comp
    (G.nearRows_measurable (G.measurable_residualLoad hu))

theorem borelCoverage_complement (hd : G.Regular d) (hA : G.IsSide A)
    (hk : k ∈ G.borelCoverage A) : (d-1)*k ∈ G.borelCoverage Aᶜ := by
  obtain ⟨v,hv,mv⟩ := (borel_coverage_iff hA k).mp hk
  exact (borel_coverage_iff hA.compl _).mpr
    ⟨_, hv.reverseCover hd hA, G.measurable_reverseCover d mv⟩

/-- The Borel one-sided list as an additive submonoid, parallel to
clopenCoverage. Its underlying set is definitionally borelCoverage. -/
def borelCoverageMonoid (G : Graph V I) (A : Set V) : AddSubmonoid ℕ where
  carrier := G.borelCoverage A
  zero_mem' := ⟨0,⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,by simp,by simp⟩,measurable_const⟩
  add_mem' := by
    rintro a b ⟨w,h,hw⟩ ⟨v,g,hv⟩
    refine ⟨w+v,⟨⟨?_,?_⟩,?_,?_⟩,hw.add hv⟩
    · intro x i hx
      simp [h.off _ _ hx,g.off _ _ hx]
    · intro x i hx
      simp [h.symm _ _ hx,g.symm _ _ hx]
    · intro x hx
      simpa [Finset.sum_add_distrib] using add_le_add (h.source x hx) (g.source x hx)
    · intro x hx
      simpa [Finset.sum_add_distrib] using add_le_add (h.target x hx) (g.target x hx)

theorem cofinite_borelCoverage [CompactSpace V] (hd : G.Regular d) (hd' : 0 < d)
    (h : ¬ HasInvariantProb G.pairs) (A : Set V) :
    (G.borelCoverage A)ᶜ.Finite :=
  (cofinite_borel hd hd' h).subset (Set.compl_subset_compl.mpr (G.borel_le_coverage A))


/-- The Borel matching list is exactly the intersection of the two
one-sided lists. Run the same construction as in Section 2.1, testing
measurability of the selected copies one fiber at a time. -/
theorem borelSpectrum_eq_inter (G : Graph V I) :
    (G.borelSpectrum : Set ℕ) = G.borelCoverage G.left ∩ G.borelCoverage G.leftᶜ := by
  apply Set.Subset.antisymm (Set.subset_inter (G.borel_le_coverage _) (G.borel_le_coverage _))
  rintro k ⟨hl,hr⟩
  obtain ⟨u,hu,mu⟩ := (borel_coverage_iff G.left_isSide k).mp hl
  obtain ⟨v,hv,mv⟩ := (borel_coverage_iff G.right_isSide k).mp hr
  let fibers (S : Set (V × Fin k)) := ∀ a, MeasurableSet {x | (x,a) ∈ S}
  have instr {w : V → PartialInstructions I k}
      (hw : @Measurable V (PartialInstructions I k) _ ⊤ w) (a : Fin k) (q) :
      MeasurableSet {x | w x a = q} :=
    hw (t := {r | r a = q}) trivial
  have move {w : V → PartialInstructions I k}
      (hw : @Measurable V (PartialInstructions I k) _ ⊤ w)
      {S : Set (V × Fin k)} (hS : fibers S) : fibers (ClopenCB.move G w S) := by
    intro a
    have he : {x | (x,a) ∈ ClopenCB.move G w S} =
        ⋃ i, ⋃ b, {x | w x a = some (i,b)} ∩
          ((G.turn i) ⁻¹' {y | (y,b) ∈ S}) := by
      ext x
      simp [ClopenCB.move]
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun b =>
      (instr hw _ _).inter ((G.turn i).continuous.measurable (hS b))
  have stage (n) : fibers (ClopenCB.stage G u v n) := by
    induction n with
    | zero => exact fun a => instr mv a none
    | succ n ih => exact fun a => (instr mv a none).union (move mv (move mu ih) a)
  have limit : fibers (ClopenCB.limitSet G u v) := by
    intro a
    have he : {x | (x,a) ∈ ClopenCB.limitSet G u v} =
        ⋃ n, {x | (x,a) ∈ ClopenCB.stage G u v n} := by
      ext x
      simp [ClopenCB.limitSet]
    rw [he]
    exact MeasurableSet.iUnion fun n => stage n a
  let S := ClopenCB.marked G u (ClopenCB.limitSet G u v)
  have mark : fibers S := fun a => (limit a).union (move mu limit a)
  have h₀ : ClopenCB.start v ⊆ ClopenCB.limitSet G u v :=
    Set.subset_iUnion (ClopenCB.stage G u v) 0
  obtain ⟨p,hp⟩ := ClopenCB.total hu h₀ (ClopenCB.limit_left hu hv)
  have hp' : ∀ a q, MeasurableSet {x | p x a = q} := by
    intro a q
    have he : {x | p x a = q} =
        ({x | (x,a) ∈ S} ∩ {x | u x a = some q}) ∪
        ({x | (x,a) ∈ S}ᶜ ∩ {x | v x a = some q}) := by
      ext x
      have eq : (if (x,a) ∈ S then u x a else v x a) = some (p x a) := hp x a
      by_cases hx : (x,a) ∈ S
      · rw [ite_eq_left hx] at eq
        simp [hx,eq]
      · rw [ite_eq_right hx] at eq
        simp [hx,eq]
    rw [he]
    exact ((mark a).inter (instr mu a _)).union ((mark a).compl.inter (instr mv a _))
  let : MeasurableSpace I := ⊤
  have hm : Measurable p := measurable_pi_iff.mpr fun a =>
    measurable_to_countable' fun q => hp' a q
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  exact (G.borelSpectrum_iff k).mpr ⟨p, ClopenCB.matching hu hv hp,hm⟩


/-- The necessary arithmetic conditions from §9.1 in the absence of an
invariant probability. Each Admissible pair records inclusion, membership
of d in the smaller list, and cofiniteness of the larger list. -/
theorem coverage_lists_necessary [CompactSpace V] (hd : G.Regular d) (hd' : 0 < d)
    (h : ¬ HasInvariantProb G.pairs) (hA : A = G.left ∨ A = G.leftᶜ) :
    Admissible d G.clopenSpectrum (G.clopenCoverage A) ∧
    Admissible d (G.clopenCoverage A) (G.borelCoverageMonoid A) ∧
    (∀ k ∈ G.clopenCoverage A, (d-1)*k ∈ G.clopenCoverage Aᶜ) ∧
    (∀ k ∈ G.borelCoverage A, (d-1)*k ∈ G.borelCoverage Aᶜ) := by
  have hs : G.IsSide A := by
    rcases hA with rfl | rfl
    · exact G.left_isSide
    · exact G.right_isSide
  exact ⟨⟨G.degree_mem hd, G.clopen_le_coverage A, cofinite_clopenCoverage hd hd' h hA⟩,
    ⟨G.clopen_le_coverage A (G.degree_mem hd), G.coverage_mono A, cofinite_borelCoverage hd hd' h A⟩,
    fun _ hk => clopenCoverage_complement hd hs hk,
    fun _ hk => borelCoverage_complement hd hs hk⟩

end Paper2.Graph
