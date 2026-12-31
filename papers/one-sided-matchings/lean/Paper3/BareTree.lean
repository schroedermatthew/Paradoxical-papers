import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Regular
import Paper3.Basic
import Paper3.RWord

/-!
# Paper 3, §3.2 & Appendix A.1: Local specifications `TreeSpec` and bare marked trees `BareTree`

Defines `TreeSpec d`, `BareRaw`, `bareStarAt`, `IsBareValid`, `BareTree spec` (Appendix A's `𝒯`),
compact metrizable topology instances, and the rerooting involution `bareTurn`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Local tree specification `TreeSpec` (§3.2, §4.2, §9, Appendix A) -/

/-- A local specification for marked rooted trees of degree between `2` and `d` (§3.2, §4.2, §A.1). -/
structure TreeSpec (d : ℕ) where
  Col : Type
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  VType : Type
  [finVType : Fintype VType]
  [decVType : DecidableEq VType]
  [inhVType : Inhabited VType]
  [topVType : TopologicalSpace VType]
  [discVType : DiscreteTopology VType]
  side : VType → Bool
  E : Type
  [topE : TopologicalSpace E]
  [compE : CompactSpace E]
  [t2E : T2Space E]
  [scE : SecondCountableTopology E]
  [tdE : TotallyDisconnectedSpace E]
  [inhE : Inhabited E]
  /-- A star records the center's vertex type and, for each color, either `inl ()` (absent)
  or `inr (neighbor type, edge mark)`. -/
  allowedStar : Set (VType × (Col → Unit ⊕ (VType × E)))
  isClosed_allowedStar : IsClosed allowedStar
  nonempty_allowedStar : allowedStar.Nonempty
  star_bipartite : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) → side t' = !side s.1
  star_deg : ∀ s ∈ allowedStar,
    2 ≤ (Finset.univ.filter fun c => (s.2 c).isRight).card ∧
    (Finset.univ.filter fun c => (s.2 c).isRight).card ≤ d
  star_extend : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) →
    ∃ s' ∈ allowedStar, s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, e)

attribute [instance] TreeSpec.finCol TreeSpec.decCol TreeSpec.finVType TreeSpec.decVType
  TreeSpec.inhVType TreeSpec.topVType TreeSpec.discVType TreeSpec.topE TreeSpec.compE
  TreeSpec.t2E TreeSpec.scE TreeSpec.tdE TreeSpec.inhE

namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

abbrev StarData := spec.VType × (spec.Col → Unit ⊕ (spec.VType × spec.E))

/-! ### `BareTree spec` (Appendix A's `𝒯`: types, edge marks, 1 free bit) -/

/-- Ambient coordinate space for `BareTree spec`: compact, T2, second-countable, totally disconnected. -/
abbrev BareRaw (spec : TreeSpec d) :=
  RWord spec.Col → Bool × spec.VType × spec.E × Bool

/-- Star read at vertex `w` from raw coordinates `x`. -/
def bareStarAt (x : BareRaw spec) (w : RWord spec.Col) : spec.StarData :=
  ((x w).2.1, fun c =>
    if (x (w.neighbor c)).1 then
      Sum.inr ((x (w.neighbor c)).2.1, (x (w.edgeWord c)).2.2.1)
    else Sum.inl ())

/-- Validity predicate defining `BareTree spec` as a closed subset of `BareRaw spec`. -/
def IsBareValid (x : BareRaw spec) : Prop :=
  (x RWord.nil).1 = true ∧
  (x RWord.nil).2.2.1 = default ∧
  (∀ w : RWord spec.Col, w ≠ RWord.nil → (x w).1 = true → (x w.parent).1 = true) ∧
  (∀ w : RWord spec.Col, (x w).1 = false →
    (x w).2.1 = default ∧ (x w).2.2.1 = default ∧ (x w).2.2.2 = false) ∧
  (∀ w : RWord spec.Col, (x w).1 = true → spec.bareStarAt x w ∈ spec.allowedStar)

/-- **Appendix A.1 (`𝒯`)**: the space of marked rooted trees with 1 free bit and no distance marks. -/
abbrev BareTree (spec : TreeSpec d) := {x : BareRaw spec // spec.IsBareValid x}

theorem continuous_bareStarAt (w : RWord spec.Col) : Continuous (fun x : BareRaw spec => spec.bareStarAt x w) := by
  refine Continuous.prodMk ?_ (continuous_pi fun c => ?_)
  · exact (continuous_fst.comp continuous_snd).comp (continuous_apply w)
  · -- Piecewise on the clopen `{x | (x (w.neighbor c)).1 = true}`
    let U : Set (BareRaw spec) := {x | (x (w.neighbor c)).1 = true}
    have hU : IsClopen U := by
      have hc : Continuous (fun x : BareRaw spec => (x (w.neighbor c)).1) :=
        continuous_fst.comp (continuous_apply (w.neighbor c))
      exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x (w.neighbor c)).1 = true
    · have hEq : (fun y : BareRaw spec => (spec.bareStarAt y w).2 c) =ᶠ[nhds x]
          fun y => Sum.inr ((y (w.neighbor c)).2.1, (y (w.edgeWord c)).2.2.1) := by
        filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        change (y (w.neighbor c)).1 = true at hy
        simp [bareStarAt, hy]
      have hcont : Continuous (fun y : BareRaw spec =>
          (Sum.inr ((y (w.neighbor c)).2.1, (y (w.edgeWord c)).2.2.1) : Unit ⊕ (spec.VType × spec.E))) :=
        continuous_inr.comp (((continuous_fst.comp continuous_snd).comp (continuous_apply (w.neighbor c))).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp (continuous_apply (w.edgeWord c))))
      exact hcont.continuousAt.congr hEq.symm
    · have hEq : (fun y : BareRaw spec => (spec.bareStarAt y w).2 c) =ᶠ[nhds x] fun _ => Sum.inl () := by
        filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
        have hfalse : (y (w.neighbor c)).1 = false := by
          cases h : (y (w.neighbor c)).1 <;> simp_all [U]
        simp [bareStarAt, hfalse]
      exact continuousAt_const.congr hEq.symm

theorem isClosed_isBareValid : IsClosed {x : BareRaw spec | spec.IsBareValid x} := by
  have hc_pres (w : RWord spec.Col) : Continuous (fun x : BareRaw spec => (x w).1) :=
    continuous_fst.comp (continuous_apply w)
  have hc_vt (w : RWord spec.Col) : Continuous (fun x : BareRaw spec => (x w).2.1) :=
    (continuous_fst.comp continuous_snd).comp (continuous_apply w)
  have hc_em (w : RWord spec.Col) : Continuous (fun x : BareRaw spec => (x w).2.2.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp (continuous_apply w)
  have hc_bit (w : RWord spec.Col) : Continuous (fun x : BareRaw spec => (x w).2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp (continuous_apply w)
  have h1 : IsClosed {x : BareRaw spec | (x RWord.nil).1 = true} :=
    isClosed_eq (hc_pres RWord.nil) continuous_const
  have h2 : IsClosed {x : BareRaw spec | (x RWord.nil).2.2.1 = default} :=
    isClosed_eq (hc_em RWord.nil) continuous_const
  have h3 : IsClosed {x : BareRaw spec | ∀ w : RWord spec.Col, w ≠ RWord.nil → (x w).1 = true → (x w.parent).1 = true} := by
    have hEq : {x : BareRaw spec | ∀ w : RWord spec.Col, w ≠ RWord.nil → (x w).1 = true → (x w.parent).1 = true} =
        ⋂ (w : RWord spec.Col) (_ : w ≠ RWord.nil),
          ({x | (x w).1 = false} ∪ {x | (x w.parent).1 = true}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h w hw
        cases hb : (x w).1
        · exact Or.inl rfl
        · exact Or.inr (h w hw hb)
      · intro h w hw ht
        rcases h w hw with hf | hp
        · rw [ht] at hf; cases hf
        · exact hp
    rw [hEq]
    refine isClosed_iInter fun w => isClosed_iInter fun _ =>
      (isClosed_eq (hc_pres w) continuous_const).union (isClosed_eq (hc_pres w.parent) continuous_const)
  have h4 : IsClosed {x : BareRaw spec | ∀ w : RWord spec.Col, (x w).1 = false →
      (x w).2.1 = default ∧ (x w).2.2.1 = default ∧ (x w).2.2.2 = false} := by
    have hEq : {x : BareRaw spec | ∀ w : RWord spec.Col, (x w).1 = false →
        (x w).2.1 = default ∧ (x w).2.2.1 = default ∧ (x w).2.2.2 = false} =
        ⋂ (w : RWord spec.Col),
          ({x | (x w).1 = true} ∪
            ({x | (x w).2.1 = default} ∩ {x | (x w).2.2.1 = default} ∩ {x | (x w).2.2.2 = false})) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro h w
        cases hb : (x w).1
        · exact Or.inr ⟨⟨(h w hb).1, (h w hb).2.1⟩, (h w hb).2.2⟩
        · exact Or.inl rfl
      · intro h w hf
        rcases h w with ht | ⟨⟨h1, h2⟩, h3⟩
        · rw [hf] at ht; cases ht
        · exact ⟨h1, h2, h3⟩
    rw [hEq]
    refine isClosed_iInter fun w =>
      (isClosed_eq (hc_pres w) continuous_const).union
        (((isClosed_eq (hc_vt w) continuous_const).inter (isClosed_eq (hc_em w) continuous_const)).inter
          (isClosed_eq (hc_bit w) continuous_const))
  have h5 : IsClosed {x : BareRaw spec | ∀ w : RWord spec.Col, (x w).1 = true → spec.bareStarAt x w ∈ spec.allowedStar} := by
    have hEq : {x : BareRaw spec | ∀ w : RWord spec.Col, (x w).1 = true → spec.bareStarAt x w ∈ spec.allowedStar} =
        ⋂ (w : RWord spec.Col),
          ({x | (x w).1 = false} ∪ {x | spec.bareStarAt x w ∈ spec.allowedStar}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h w
        cases hb : (x w).1
        · exact Or.inl rfl
        · exact Or.inr (h w hb)
      · intro h w ht
        rcases h w with hf | hs
        · rw [ht] at hf; cases hf
        · exact hs
    rw [hEq]
    refine isClosed_iInter fun w =>
      (isClosed_eq (hc_pres w) continuous_const).union
        (spec.isClosed_allowedStar.preimage (spec.continuous_bareStarAt w))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem metrizable_of_compact_t2_sc (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace X :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable X

theorem subtype_secondCountable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (P : X → Prop) : SecondCountableTopology {x : X // P x} :=
  (Topology.IsInducing.mk (f := (Subtype.val : {x : X // P x} → X)) rfl).secondCountableTopology


instance instCompactBareTree : CompactSpace (BareTree spec) :=
  isCompact_iff_compactSpace.mp (spec.isClosed_isBareValid.isCompact)

instance instSecondCountableBareTree : SecondCountableTopology (BareTree spec) :=
  subtype_secondCountable spec.IsBareValid

instance instMetrizableBareTree : TopologicalSpace.MetrizableSpace (BareTree spec) :=
  metrizable_of_compact_t2_sc (BareTree spec)

instance instTotallyDisconnectedBareTree : TotallyDisconnectedSpace (BareTree spec) :=
  inferInstance

/-- Reroot a raw bare tree across color `c`. -/
def bareRerootRaw (c : spec.Col) (x : BareRaw spec) : BareRaw spec :=
  fun w =>
    ((x (w.step c)).1,
     (x (w.step c)).2.1,
     RWord.rerootEdge default c (fun u => (x u).2.2.1) w,
     (x (w.step c)).2.2.2)

theorem bareRerootRaw_invol (c : spec.Col) {x : BareRaw spec} (hx : (x RWord.nil).2.2.1 = default) :
    spec.bareRerootRaw c (spec.bareRerootRaw c x) = x := by
  funext w
  simp only [bareRerootRaw, RWord.step_invol]
  have he := congrFun (RWord.rerootEdge_invol (default : spec.E) c (f := fun u => (x u).2.2.1) hx) w
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext he rfl))

theorem continuous_bareRerootRaw (c : spec.Col) : Continuous (spec.bareRerootRaw c) := by
  refine continuous_pi fun w => ?_
  refine Continuous.prodMk (continuous_fst.comp (continuous_apply (w.step c))) ?_
  refine Continuous.prodMk ((continuous_fst.comp continuous_snd).comp (continuous_apply (w.step c))) ?_
  refine Continuous.prodMk ?_ ((continuous_snd.comp (continuous_snd.comp continuous_snd)).comp (continuous_apply (w.step c)))
  unfold RWord.rerootEdge
  split_ifs
  · exact continuous_const
  · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp (continuous_apply (RWord.single c))
  · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp (continuous_apply (w.step c))

theorem bareStarAt_reroot (c : spec.Col) (x : BareRaw spec) (w : RWord spec.Col) :
    spec.bareStarAt (spec.bareRerootRaw c x) w = spec.bareStarAt x (w.step c) := by
  simp only [bareStarAt, bareRerootRaw, RWord.step_neighbor_comm]
  congr 1
  funext c'
  rw [RWord.rerootEdge_edgeWord]

theorem isBareValid_reroot (c : spec.Col) {x : BareRaw spec} (hx : spec.IsBareValid x)
    (hact : (x (RWord.single c)).1 = true) : spec.IsBareValid (spec.bareRerootRaw c x) := by
  obtain ⟨hroot, hrem, hpref, hdum, hstar⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [bareRerootRaw] using hact
  · simp [bareRerootRaw, RWord.rerootEdge]
  · intro w hw0 hpres
    simp only [bareRerootRaw] at hpres ⊢
    by_cases h1 : w = RWord.single c
    · subst h1
      have hpar : (RWord.single c).parent = RWord.nil := by ext; simp [RWord.parent, RWord.single, RWord.nil]
      rw [hpar, RWord.step_nil]; exact hact
    · -- For `w ≠ nil, w ≠ single c`, check `w.parent.step c`.
      match hw : w.1 with
      | [] => exact (hw0 (Subtype.ext hw)).elim
      | [a] =>
        have ha : a ≠ c := fun h => h1 (Subtype.ext (by simp [hw, RWord.single, h]))
        have hpar : w.parent = RWord.nil := Subtype.ext (by simp [RWord.parent, hw, RWord.nil])
        rw [hpar, RWord.step_nil]; exact hact
      | a :: b :: rest =>
        have hpar_eq : w.parent.1 = a :: (b :: rest).dropLast := by simp [RWord.parent, hw]
        by_cases hca : c = a
        · subst a
          have hs1 : (w.step c).1 = b :: rest := by simp [RWord.step, hw, RWord.stepList]
          have hs2 : (w.parent.step c).1 = (b :: rest).dropLast := by simp [RWord.step, hpar_eq, RWord.stepList]
          have hpar_step : w.parent.step c = (w.step c).parent := Subtype.ext (by rw [hs2]; simp [RWord.parent, hs1])
          rw [hpar_step]
          exact hpref (w.step c) (by intro h; have := congrArg Subtype.val h; simp [hs1, RWord.nil] at this) hpres
        · have hs1 : (w.step c).1 = c :: a :: b :: rest := by simp [RWord.step, hw, RWord.stepList, hca]
          have hs2 : (w.parent.step c).1 = c :: a :: (b :: rest).dropLast := by
            simp [RWord.step, hpar_eq, RWord.stepList, hca]
          have hpar_step : w.parent.step c = (w.step c).parent := Subtype.ext (by rw [hs2]; simp [RWord.parent, hs1])
          rw [hpar_step]
          exact hpref (w.step c) (by intro h; have := congrArg Subtype.val h; simp [hs1, RWord.nil] at this) hpres
  · intro w hfalse
    simp only [bareRerootRaw] at hfalse ⊢
    have h0 : w ≠ RWord.nil := by intro h; subst h; simp [hact] at hfalse
    have h1 : w ≠ RWord.single c := by intro h; subst h; simp [hroot] at hfalse
    have hd := hdum (w.step c) hfalse
    simp only [RWord.rerootEdge, ite_eq_right h0, ite_eq_right h1]
    exact hd
  · intro w hpres
    rw [spec.bareStarAt_reroot]
    exact hstar (w.step c) hpres

/-- Rerooting across color `c` as an involutive homeomorphism of `BareTree spec` (identity where `c` is absent). -/
def bareTurn (c : spec.Col) : BareTree spec ≃ₜ BareTree spec := by
  let f (x : BareTree spec) : BareTree spec :=
    if h : (x.1 (RWord.single c)).1 = true then
      ⟨spec.bareRerootRaw c x.1, spec.isBareValid_reroot c x.2 h⟩
    else x
  have hinvol : ∀ x, f (f x) = x := fun x => by
    by_cases h : (x.1 (RWord.single c)).1 = true
    · have h' : ((spec.bareRerootRaw c x.1) (RWord.single c)).1 = true := by
        simp [bareRerootRaw, x.2.1]
      apply Subtype.ext
      simp only [f, dite_eq_left h, dite_eq_left h']
      exact spec.bareRerootRaw_invol c x.2.2.1
    · simp [f, h]
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    let U : Set (BareTree spec) := {x | (x.1 (RWord.single c)).1 = true}
    have hU : IsClopen U := by
      have hc : Continuous (fun x : BareTree spec => (x.1 (RWord.single c)).1) :=
        continuous_fst.comp ((continuous_apply (RWord.single c)).comp continuous_subtypeVal)
      exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x.1 (RWord.single c)).1 = true
    · have hEq : (fun y : BareTree spec => (f y).1) =ᶠ[nhds x] fun y : BareTree spec => spec.bareRerootRaw c y.1 := by
        filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        change (y.1 (RWord.single c)).1 = true at hy
        simp [f, hy]
      exact ((spec.continuous_bareRerootRaw c).comp continuous_subtypeVal).continuousAt.congr hEq.symm
    · have hEq : (fun y : BareTree spec => (f y).1) =ᶠ[nhds x] Subtype.val := by
        filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [f, show (y.1 (RWord.single c)).1 ≠ true from hy]
      exact continuous_subtypeVal.continuousAt.congr hEq.symm
  exact ⟨⟨f, f, hinvol, hinvol⟩, hcont, hcont⟩


end TreeSpec
end Paper3
