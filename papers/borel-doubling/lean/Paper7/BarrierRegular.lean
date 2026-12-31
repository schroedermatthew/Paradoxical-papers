import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Paper 7 §11.3. Regularity of a compression with dense image

These conclusions use only density, a finite move set, and completeness
of the omitted set. Injectivity is unnecessary for this step.
-/

open Set Function Filter Topology

namespace Paper7.Barrier

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y] {F : Y → Y}

omit [TopologicalSpace Y] [ContinuousConstSMul G Y] in
/-- The image is the finite union of these equality sets. -/
theorem finite_image_formula (S : Finset G) (move : ∀ x, ∃ g ∈ S, g • x = F x) :
    range F = ⋃ g ∈ S, {y | F (g⁻¹ • y) = y} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨g,hg,eq⟩ := move x
    refine mem_iUnion₂.mpr ⟨g,hg,?_⟩
    change F (g⁻¹ • F x) = F x
    rw [← eq, inv_smul_smul, eq]
  · intro h
    obtain ⟨g,_,he⟩ := mem_iUnion₂.mp h
    exact ⟨g⁻¹ • y,he⟩

theorem omitted_measurable [MeasurableSpace Y] [BorelSpace Y] [MeasurableEq Y]
    (S : Finset G) (move : ∀ x, ∃ g ∈ S, g • x = F x) (hf : Measurable F) :
    MeasurableSet (range F)ᶜ := by
  rw [finite_image_formula S move]
  exact (MeasurableSet.biUnion S.countable_toSet fun g _ =>
    measurableSet_eq_fun (hf.comp (continuous_const_smul _).measurable) measurable_id).compl

section Baire
variable [Nonempty Y] [BaireSpace Y] [Countable G]

/-- A complete section in a nonempty Baire space is nonmeagre. -/
theorem complete_nonmeagre {D : Set Y} (hit : ∀ x : Y, ∃ g : G, g • x ∈ D) :
    ¬ IsMeagre D := by
  intro h
  have cov : (⋃ g : G, (fun x => g • x) ⁻¹' D) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨g,hg⟩ := hit x
    exact mem_iUnion.mpr ⟨g,hg⟩
  apply not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := Y))
  rw [← cov]
  exact isMeagre_iUnion fun g => IsMeagre.preimage_of_isOpenMap (continuous_const_smul g)
    (Homeomorph.smul g).isOpenMap h

/-- A dense Gδ contains an entire orbit, so its complement cannot be complete. -/
theorem no_dense_Gδ {U : Set Y} (hit : ∀ x : Y, ∃ g : G, g • x ∉ U)
    (hd : Dense U) (hu : IsGδ U) : False := by
  have d : Dense (⋂ g : G, (fun x => g • x) ⁻¹' U) :=
    dense_iInter_of_Gδ (fun g => hu.preimage (continuous_const_smul g))
      (fun g => hd.preimage (Homeomorph.smul g).isOpenMap)
  obtain ⟨x,hx⟩ := d.nonempty
  obtain ⟨g,hg⟩ := hit x
  exact hg (mem_iInter.mp hx g)

/-- In particular the omitted set cannot be a countable union of closed sets. -/
theorem omitted_not_Fsigma (dense : DenseRange F)
    (hit : ∀ x : Y, ∃ g : G, g • x ∉ range F)
    (K : ℕ → Set Y) (closed : ∀ i, IsClosed (K i)) :
    (range F)ᶜ ≠ ⋃ i, K i := by
  intro h
  apply no_dense_Gδ hit dense
  rw [← compl_compl (range F), h, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun i => (closed i).isOpen_compl

end Baire

/-- An omitted point has a discontinuous possible preimage. Otherwise
the finitely many strict inequalities persist on one neighborhood. -/
theorem discontinuous_preimage [T2Space Y] (S : Finset G)
    (move : ∀ x, ∃ g ∈ S, g • x = F x) (dense : DenseRange F)
    (y : Y) (miss : y ∉ range F) :
    ∃ g ∈ S, ¬ContinuousAt F (g⁻¹ • y) := by
  by_contra! h
  have he : ∀ᶠ z in 𝓝 y, ∀ g ∈ S, F (g⁻¹ • z) ≠ z := by
    refine (eventually_all_finset S).mpr fun g hg => ?_
    have ht : ContinuousAt (fun z => (F (g⁻¹ • z), z)) y :=
      ((h g hg).comp (continuous_const_smul g⁻¹).continuousAt).prodMk_nhds continuousAt_id
    exact ht.preimage_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
      (show F (g⁻¹ • y) ≠ y from fun e => miss ⟨_,e⟩))
  obtain ⟨z,hz,hn⟩ := ((mem_closure_iff_frequently.mp (dense y)).and_eventually he).exists
  rw [finite_image_formula S move] at hz
  obtain ⟨g,hg,e⟩ := mem_iUnion₂.mp hz
  exact hn g hg e

variable [Nonempty Y] [BaireSpace Y] [Countable G]

/-- A compression with dense image is discontinuous on a nonempty open set. -/
theorem discontinuous_open [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    (S : Finset G) (move : ∀ x, ∃ g ∈ S, g • x = F x)
    (dense : DenseRange F) (hit : ∀ x : Y, ∃ g : G, g • x ∉ range F) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ¬ContinuousAt F x := by
  let C := {x | ContinuousAt F x}
  have complete : ∀ x : Y, ∃ g : G, g • x ∉ C := by
    intro x
    obtain ⟨g,hg⟩ := hit x
    obtain ⟨s,_,hs⟩ := discontinuous_preimage S move dense _ hg
    exact ⟨s⁻¹*g,by rw [mul_smul]; exact hs⟩
  refine ⟨(closure C)ᶜ,isClosed_closure.isOpen_compl,?_,fun _ hx hc => hx (subset_closure hc)⟩
  by_contra h
  exact no_dense_Gδ complete (fun x => by_contra fun e => h ⟨x,e⟩)
    (IsGδ.setOfPred_continuousAt F)

omit [Nonempty Y] [BaireSpace Y] in
/-- Equality with a pointwise limit is Gδ. The countable test asks for
arbitrarily late approximations within each positive rational distance. -/
theorem equal_limit_Gδ [TopologicalSpace.MetrizableSpace Y]
    (f : ℕ → Y → Y) (hc : ∀ j, Continuous (f j))
    (conv : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (F x))) :
    IsGδ {y | F y = y} := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  let Q := {q : ℚ // 0 < q}
  let U := fun (q : Q) (N : ℕ) => ⋃ j ≥ N, {y | dist (f j y) y < q.val}
  have eq : {y | F y = y} = ⋂ q : Q, ⋂ N, U q N := by
    ext y
    have tend := (conv y).dist (tendsto_const_nhds (x := y))
    simp only [U,mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro h q N
      have hq : dist (F y) y < (q.val : ℝ) := by
        rw [h,dist_self]
        exact_mod_cast q.property
      obtain ⟨j,hj,hlt⟩ := ((eventually_ge_atTop N).and (tend.eventually_lt_const hq)).exists
      exact ⟨j,hj,hlt⟩
    · intro h
      by_contra ne
      obtain ⟨q,hp,hl⟩ := exists_rat_btwn (dist_pos.mpr ne)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (tend.eventually_const_lt hl)
      obtain ⟨j,hj,ht⟩ := h ⟨q,by exact_mod_cast hp⟩ N
      exact (hN j hj).not_ge ht.le
  rw [eq]
  exact IsGδ.iInter fun q => IsGδ.iInter_of_isOpen fun N =>
    isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      isOpen_lt ((hc j).dist continuous_id) continuous_const

/-- A pointwise limit of continuous maps would have a Gδ image by the
finite move formula. -/
theorem not_baire_one [TopologicalSpace.MetrizableSpace Y] (S : Finset G)
    (move : ∀ x, ∃ g ∈ S, g • x = F x) (dense : DenseRange F)
    (hit : ∀ x : Y, ∃ g : G, g • x ∉ range F)
    (f : ℕ → Y → Y) (hc : ∀ j, Continuous (f j))
    (conv : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (F x))) : False := by
  apply no_dense_Gδ hit dense
  rw [finite_image_formula S move]
  apply IsGδ.biUnion S.finite_toSet
  intro g _
  exact equal_limit_Gδ (fun j x => f j (g⁻¹ • x))
    (fun j => (hc j).comp (continuous_const_smul g⁻¹)) (fun x => conv (g⁻¹ • x))

end Paper7.Barrier
