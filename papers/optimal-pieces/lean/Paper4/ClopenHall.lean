import Paper4.Matching

/-!
# Paper 4: clopen Hall for rows of motions (Section 4.1)

This is Theorem A of Paper 1 for the space of all vertices, that is, of the sources and the tagged targets. The labels are the maps
`x ↦ s i • x` from the sources to row `row i`.
-/

namespace Paper4

open Topology Paper1

section Subspace

variable {X ι : Type*} [TopologicalSpace X] {W : Set X}

open Classical in
/-- A homeomorphism between two subsets of `W`, as a homeomorphism between two subsets of the space `W`. -/
noncomputable def onSubspace (e : PartialHomeomorph X X) (h₁ : e.source ⊆ W) (h₂ : e.target ⊆ W) : PartialHomeomorph W W where
  toFun x := if h : (x : X) ∈ e.source then ⟨e x, h₂ (e.toPartialEquiv.map_source h)⟩ else x
  invFun y := if h : (y : X) ∈ e.target then ⟨e.symm y, h₁ (e.toPartialEquiv.map_target h)⟩ else y
  source := (↑) ⁻¹' e.source
  target := (↑) ⁻¹' e.target
  map_source' := by
    intro x hx
    change (x : X) ∈ e.source at hx
    rw [dif_pos hx]
    exact e.toPartialEquiv.map_source hx
  map_target' := by
    intro y hy
    change (y : X) ∈ e.target at hy
    rw [dif_pos hy]
    exact e.toPartialEquiv.map_target hy
  left_inv' := by
    intro x hx
    have h3 : e x ∈ e.target := e.toPartialEquiv.map_source hx
    simp only [dif_pos (show (x : X) ∈ e.source from hx), dif_pos h3]
    exact Subtype.ext (e.toPartialEquiv.left_inv hx)
  right_inv' := by
    intro y hy
    have h3 : e.symm y ∈ e.source := e.toPartialEquiv.map_target hy
    simp only [dif_pos (show (y : X) ∈ e.target from hy), dif_pos h3]
    exact Subtype.ext (e.toPartialEquiv.right_inv hy)
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict, Topology.IsInducing.subtypeVal.continuous_iff]
    have h3 := (continuousOn_iff_continuous_restrict.1 e.continuousOn_toFun).comp
      (show Continuous fun x : (Subtype.val ⁻¹' e.source : Set W) => (⟨x.1.1, x.2⟩ : e.source) from
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    refine h3.congr fun x => ?_
    have h4 : (x.1 : X) ∈ e.source := x.2
    simp [h4]
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict, Topology.IsInducing.subtypeVal.continuous_iff]
    have h3 := (continuousOn_iff_continuous_restrict.1 e.continuousOn_invFun).comp
      (show Continuous fun x : (Subtype.val ⁻¹' e.target : Set W) => (⟨x.1.1, x.2⟩ : e.target) from
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    refine h3.congr fun x => ?_
    have h4 : (x.1 : X) ∈ e.target := x.2
    simp [h4]

theorem coe_onSubspace {e : PartialHomeomorph X X} {h₁ : e.source ⊆ W} {h₂ : e.target ⊆ W} {x : W} (hx : (x : X) ∈ e.source) :
    ((onSubspace e h₁ h₂ x : W) : X) = e x := by
  classical
  exact congrArg Subtype.val (dif_pos hx)

variable {h : ι → PartialHomeomorph X X} {h₁ : ∀ i, (h i).source ⊆ W} {h₂ : ∀ i, (h i).target ⊆ W}

theorem labelGraph_onSubspace {x y : W} :
    (labelGraph fun i => onSubspace (h i) (h₁ i) (h₂ i)).Adj x y ↔ (labelGraph h).Adj x y := by
  have key : ∀ x y : W, (∃ i, x ∈ (onSubspace (h i) (h₁ i) (h₂ i)).source ∧ onSubspace (h i) (h₁ i) (h₂ i) x = y) ↔
      ∃ i, (x : X) ∈ (h i).source ∧ h i x = y := by
    intro x y
    refine exists_congr fun i => ⟨fun ⟨h3, h4⟩ => ⟨h3, ?_⟩, fun ⟨h3, h4⟩ => ⟨h3, Subtype.ext ?_⟩⟩
    · rw [← h4, coe_onSubspace h3]
    · rw [coe_onSubspace h3, h4]
  unfold labelGraph
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key, Ne, Ne, Subtype.ext_iff]

theorem LS_onSubspace (hLS : LS h) : LS fun i => onSubspace (h i) (h₁ i) (h₂ i) := by
  have key : ∀ (x : W) (i : ι × Bool), x ∈ signedDom (fun i => onSubspace (h i) (h₁ i) (h₂ i)) i ↔ (x : X) ∈ signedDom h i := by
    rintro x ⟨i, _ | _⟩ <;> exact Iff.rfl
  intro x
  refine ⟨(hLS x).1.subset fun i hi => (key x i).1 hi, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually (hLS x).2] with y hy
  ext i
  exact (key y i).trans ((Set.ext_iff.1 hy i).trans (key x i).symm)

end Subspace

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z] [TopologicalSpace Z] [ContinuousConstSMul Γ Z]
  {S : Set Z} {T : J → Set Z} {row : ι → J} {s : ι → Γ}

/-- The labels of Section 4.1 as homeomorphisms between subsets of the tagged space. -/
def rowLabel (S : Set Z) (T : J → Set Z) (row : ι → J) (s : ι → Γ) (i : ι) :
    PartialHomeomorph (Sheet J × Z) (Sheet J × Z) where
  toFun p := (Sheet.target (row i), s i • p.2)
  invFun p := (Sheet.source, (s i)⁻¹ • p.2)
  source := {p | p.1 = Sheet.source ∧ p.2 ∈ S ∧ s i • p.2 ∈ T (row i)}
  target := {p | p.1 = Sheet.target (row i) ∧ p.2 ∈ T (row i) ∧ (s i)⁻¹ • p.2 ∈ S}
  map_source' := by
    rintro ⟨a, x⟩ ⟨_, h2, h3⟩
    exact ⟨rfl, h3, by simpa using h2⟩
  map_target' := by
    rintro ⟨a, x⟩ ⟨_, h2, h3⟩
    exact ⟨rfl, h3, by simpa using h2⟩
  left_inv' := by
    rintro ⟨_, x⟩ ⟨rfl, _⟩
    exact Prod.ext rfl (inv_smul_smul _ _)
  right_inv' := by
    rintro ⟨_, x⟩ ⟨rfl, _⟩
    exact Prod.ext rfl (smul_inv_smul _ _)
  continuousOn_toFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn
  continuousOn_invFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn

theorem labelGraph_rowLabel : labelGraph (rowLabel S T row s) = rowGraph S T row s := by
  have key : ∀ p q : Sheet J × Z,
      (∃ i, p ∈ (rowLabel S T row s i).source ∧ rowLabel S T row s i p = q) ↔
        p.1 = Sheet.source ∧ p.2 ∈ S ∧
          ∃ i, s i • p.2 ∈ T (row i) ∧ q = (Sheet.target (row i), s i • p.2) := by
    intro p q
    constructor
    · rintro ⟨i, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, h2, i, h3, rfl⟩
    · rintro ⟨h1, h2, i, h3, rfl⟩
      exact ⟨i, ⟨h1, h2, h3⟩, rfl⟩
  ext p q
  unfold labelGraph rowGraph
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key]

theorem eventually_iff {U : Set Z} (hU : IsClopen U) (x : Z) : ∀ᶠ u in 𝓝 x, (u ∈ U ↔ x ∈ U) := by
  by_cases h : x ∈ U
  · filter_upwards [hU.2.mem_nhds h] with u hu
    exact iff_of_true hu h
  · filter_upwards [hU.compl.2.mem_nhds h] with u hu
    exact iff_of_false hu h

theorem eventually_fst (v : Sheet J × Z) : ∀ᶠ u : Sheet J × Z in 𝓝 v, u.1 = v.1 :=
  continuous_fst.continuousAt.eventually ((isOpen_discrete {v.1}).mem_nhds rfl)

theorem rowLabel_LS [Finite ι] (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) :
    LS (rowLabel S T row s) := by
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h : ∀ i : ι × Bool, ∀ᶠ u in 𝓝 v,
      (u ∈ signedDom (rowLabel S T row s) i ↔ v ∈ signedDom (rowLabel S T row s) i) := by
    have hsnd := (continuous_snd (X := Sheet J) (Y := Z)).tendsto v
    rintro ⟨i, _ | _⟩
    · filter_upwards [eventually_fst v, hsnd.eventually (eventually_iff (hT (row i)) v.2),
        hsnd.eventually (eventually_iff (hS.preimage (continuous_const_smul (s i)⁻¹)) v.2)] with u h1 h2 h3
      change (u.1 = _ ∧ u.2 ∈ _ ∧ (s i)⁻¹ • u.2 ∈ S) ↔ (v.1 = _ ∧ v.2 ∈ _ ∧ (s i)⁻¹ • v.2 ∈ S)
      rw [h1, h2]
      exact and_congr_right fun _ => and_congr_right fun _ => h3
    · filter_upwards [eventually_fst v, hsnd.eventually (eventually_iff hS v.2),
        hsnd.eventually (eventually_iff ((hT (row i)).preimage (continuous_const_smul (s i))) v.2)]
        with u h1 h2 h3
      change (u.1 = _ ∧ u.2 ∈ _ ∧ s i • u.2 ∈ T (row i)) ↔ (v.1 = _ ∧ v.2 ∈ _ ∧ s i • v.2 ∈ T (row i))
      rw [h1, h2]
      exact and_congr_right fun _ => and_congr_right fun _ => h3
  filter_upwards [Filter.eventually_all.2 h] with u hu
  exact Set.ext hu

theorem isClopen_vertices (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) : IsClopen (vertices S T) := by
  have hside : ∀ a, IsClopen (side S T a) := by
    rintro (_ | j)
    · exact hS
    · exact hT j
  have h : ∀ v : Sheet J × Z, ∀ᶠ u in 𝓝 v, (u ∈ vertices S T ↔ v ∈ vertices S T) := by
    intro v
    filter_upwards [eventually_fst v, (continuous_snd.tendsto v).eventually
      (eventually_iff (hside v.1) v.2)] with u h1 h2
    change u.2 ∈ side S T u.1 ↔ v.2 ∈ side S T v.1
    rw [h1]
    exact h2
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [h v] with u hu
    exact fun hu' => hv (hu.1 hu')
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [h v] with u hu
    exact hu.2 hv

/-- **Clopen Hall**, with the margin (7). The sources and the targets of each row form clopen sets in a countable regular
Hausdorff space on which the motions act by homeomorphisms, and there are finitely many labels. If the
expansion condition holds with a factor greater than one, there is a perfect matching whose label pieces
are clopen. This is Theorem A of Paper 1. -/
theorem clopenHall [T2Space Z] [RegularSpace Z] [Countable Z] [Countable J] [Finite ι]
    (hS : IsClopen S) (hT : ∀ j, IsClopen (T j)) {η : ℝ} (hη : 0 < η)
    (h : Expands S T row s (1 + η)) :
    ∃ P : ι → Set Z, IsRowMatching S T row s P ∧ ∀ i, IsClopen (P i) := by
  classical
  -- the space of the vertices, its two sides and the labels
  let V := vertices S T
  let A : Set V := {p | p.1.1 = Sheet.source}
  have h₁ : ∀ i, (rowLabel S T row s i).source ⊆ V := by
    rintro i ⟨a, x⟩ ⟨h1, h2, -⟩
    change a = Sheet.source at h1
    subst h1
    exact h2
  have h₂ : ∀ i, (rowLabel S T row s i).target ⊆ V := by
    rintro i ⟨a, x⟩ ⟨h1, h2, -⟩
    change a = Sheet.target (row i) at h1
    subst h1
    exact h2
  let e : ι → PartialHomeomorph V V := fun i => onSubspace (rowLabel S T row s i) (h₁ i) (h₂ i)
  have hadj : ∀ {p q : V}, (labelGraph e).Adj p q ↔ (rowGraph S T row s).Adj p q := by
    intro p q
    rw [labelGraph_onSubspace, labelGraph_rowLabel]
  have hH : HallMargin (labelGraph e) A η := by
    intro E _
    have hfin : {q | ∃ p ∈ E, (labelGraph e).Adj p q}.Finite := by
      have h3 : {q | ∃ p ∈ E, (labelGraph e).Adj p q} ⊆
          ⋃ p ∈ E, ((↑) : V → Sheet J × Z) ⁻¹' {q | (rowGraph S T row s).Adj p q} := by
        rintro q ⟨p, hp, hpq⟩
        exact Set.mem_iUnion₂.2 ⟨p, hp, hadj.1 hpq⟩
      exact (E.finite_toSet.biUnion fun p _ => (rowGraph_finite _).preimage Subtype.val_injective.injOn).subset h3
    have h3 := h.hallOn (E.map ⟨_, Subtype.val_injective⟩) (hfin.toFinset.map ⟨_, Subtype.val_injective⟩)
      (fun p hp => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hp
        exact p.2)
      (fun p hp q hq hpq => by
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact Finset.mem_map.2 ⟨⟨q, hq⟩, hfin.mem_toFinset.2 ⟨p', hp', hadj.2 hpq⟩, rfl⟩)
    rwa [Finset.card_map, Finset.card_map, ← Set.ncard_eq_toFinset_card _ hfin] at h3
  obtain ⟨P, hP, hPs, hPt⟩ := theoremA (A := A) e (fun i p hp => (show p.1 ∈ (rowLabel S T row s i).source from hp).1)
    (fun i p hp hpA => Sheet.target_ne (row i)
      ((show p.1 ∈ (rowLabel S T row s i).target from hp).1.symm.trans hpA)) (LS_onSubspace (rowLabel_LS hS hT)) hη hH
  have hval : ∀ i {p : V}, p ∈ P i → ((e i p : V) : Sheet J × Z) = (Sheet.target (row i), s i • p.1.2) := fun i p hp =>
    coe_onSubspace (show p.1 ∈ (rowLabel S T row s i).source from (hP i).1 hp)
  -- the pieces as sets of sources
  let Q : ι → Set Z := fun i => {x | (Sheet.source, x) ∈ ((↑) '' P i : Set (Sheet J × Z))}
  have hQ : ∀ i x, x ∈ Q i ↔ ∃ hx : ((Sheet.source : Sheet J), x) ∈ V, (⟨_, hx⟩ : V) ∈ P i := by
    intro i x
    constructor
    · rintro ⟨p, hp, h3⟩
      have h4 : ((Sheet.source : Sheet J), x) ∈ V := h3 ▸ p.2
      exact ⟨h4, by rwa [show (⟨_, h4⟩ : V) = p from Subtype.ext h3.symm]⟩
    · rintro ⟨h3, h4⟩
      exact ⟨_, h4, rfl⟩
  have hsrc : ∀ i x, x ∈ Q i → x ∈ S ∧ s i • x ∈ T (row i) := fun i x hx => by
    obtain ⟨h3, h4⟩ := (hQ i x).1 hx
    exact ⟨h3, ((hP i).1 h4).2.2⟩
  have hV : IsClopen V := isClopen_vertices hS hT
  refine ⟨Q, ⟨fun i x hx => (hsrc i x hx).1, fun x hx => ?_, fun i x hx => (hsrc i x hx).2, fun j y hy => ?_⟩, fun i => ?_⟩
  · obtain ⟨i, hi, hu⟩ := hPs ⟨(Sheet.source, x), hx⟩ rfl
    exact ⟨i, (hQ i x).2 ⟨hx, hi⟩, fun i' hi' => hu i' ((hQ i' x).1 hi').2⟩
  · obtain ⟨i, ⟨p, hp, h3⟩, hu⟩ := hPt ⟨(Sheet.target j, y), hy⟩ (Sheet.target_ne j)
    have h4 := (hval i hp).symm.trans (congrArg Subtype.val h3)
    have h5 : row i = j := Sheet.target_inj (congrArg Prod.fst h4)
    have h6 : s i • p.1.2 = y := congrArg Prod.snd h4
    have hpA : p.1.1 = Sheet.source := ((hP i).1 hp).1
    refine ⟨i, ⟨h5, (hQ i _).2 ?_⟩, ?_⟩
    · rw [← h6, inv_smul_smul]
      have h7 : p.1 = (Sheet.source, p.1.2) := Prod.ext hpA rfl
      exact ⟨h7 ▸ p.2, by rwa [show (⟨_, h7 ▸ p.2⟩ : V) = p from Subtype.ext h7.symm]⟩
    · rintro i' ⟨h7, h8⟩
      obtain ⟨h9, h10⟩ := (hQ i' _).1 h8
      exact hu i' ⟨_, h10, Subtype.ext ((hval i' h10).trans (Prod.ext (congrArg Sheet.target h7) (smul_inv_smul (s i') y)))⟩
  · have h3 : IsClopen ((↑) '' P i : Set (Sheet J × Z)) :=
      ⟨hV.1.isClosedMap_subtype_val _ (hP i).2.1.1, hV.2.isOpenMap_subtype_val _ (hP i).2.1.2⟩
    exact h3.preimage (continuous_const.prodMk continuous_id)

end Paper4
