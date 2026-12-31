import Paper11.Kinds
import Paper11.MarkPoints
import Paper11.Systems

/-!
# Paper 11: the marked trees (Section 6.1)

A marked tree is an unmarked tree with a mark in each slot. Both ends of an edge show its mark. The marks at one vertex are the members of one block, each
once, or they are all infinite. The place `none` at a terminal holds the missing mark. Places that are no slots carry the value infinity, which has no
meaning there.
-/

namespace Paper11

open Set Function Filter Topology Paper3
open scoped OnePoint

namespace Kind

variable {d : ℕ} (K : Kind d)

/-- A mark at each place. -/
abbrev Marks := RWord K.Col → Option K.Col → Mk

variable {K}

/-- The rules for the marks. -/
structure IsMarked (x : K.T) (μ : K.Marks) : Prop where
  off : ∀ w s, s ∉ slots x w → μ w s = ∞
  near : ∀ w, ∀ s ∈ slots x w, ∀ s' ∈ slots x w, s ≠ s' → Near (d - 1) (μ w s) (μ w s')
  edge : ∀ w c, some c ∈ slots x w → μ (w.neighbor c) (some c) = μ w (some c)

variable (K) in
/-- **The space `H'`** of the marked trees. -/
abbrev H := {p : K.T × K.Marks // IsMarked p.1 p.2}

theorem isClosed_isMarked : IsClosed {p : K.T × K.Marks | IsMarked p.1 p.2} := by
  have hs : ∀ w s, IsClopen {p : K.T × K.Marks | s ∈ slots p.1 w} := fun w s => (isClopen_mem_slots w s).preimage continuous_fst
  have hm : ∀ w s, Continuous fun p : K.T × K.Marks => p.2 w s := fun w s =>
    (continuous_apply s).comp ((continuous_apply w).comp continuous_snd)
  have h1 : {p : K.T × K.Marks | IsMarked p.1 p.2} =
      (⋂ w, ⋂ s, {p | s ∈ slots p.1 w} ∪ {p | p.2 w s = ∞}) ∩
      ((⋂ w, ⋂ s, ⋂ s', ⋂ _ : s ≠ s', {p | s ∈ slots p.1 w}ᶜ ∪ ({p | s' ∈ slots p.1 w}ᶜ ∪ {p | Near (d - 1) (p.2 w s) (p.2 w s')})) ∩
      ⋂ w, ⋂ c, {p | some c ∈ slots p.1 w}ᶜ ∪ {p | p.2 (w.neighbor c) (some c) = p.2 w (some c)}) := by
    ext p
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun w s => (em _).imp_right (h1 w s), fun w s s' hss => ?_, fun w c => ?_⟩
      · by_cases h4 : s ∈ slots p.1 w
        · by_cases h5 : s' ∈ slots p.1 w
          · exact Or.inr (Or.inr (h2 w s h4 s' h5 hss))
          · exact Or.inr (Or.inl h5)
        · exact Or.inl h4
      · by_cases h4 : some c ∈ slots p.1 w
        · exact Or.inr (h3 w c h4)
        · exact Or.inl h4
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun w s hsw => (h1 w s).resolve_left hsw, fun w s hsw s' hs' hss => ((h2 w s s' hss).resolve_left (not_not.2 hsw)).resolve_left (not_not.2 hs'),
        fun w c hc => (h3 w c).resolve_left (not_not.2 hc)⟩
  rw [h1]
  refine (isClosed_iInter fun w => isClosed_iInter fun s => (hs w s).1.union (isClosed_eq (hm w s) continuous_const)).inter
    ((isClosed_iInter fun w => isClosed_iInter fun s => isClosed_iInter fun s' => isClosed_iInter fun _ => (hs w s).compl.1.union
      ((hs w s').compl.1.union ((Near.isClosed (d - 1)).preimage ((hm w s).prodMk (hm w s'))))).inter
    (isClosed_iInter fun w => isClosed_iInter fun c => (hs w _).compl.1.union (isClosed_eq (hm _ _) (hm _ _))))

instance instCompactH : CompactSpace K.H := isCompact_iff_compactSpace.1 isClosed_isMarked.isCompact
instance instCountableH : SecondCountableTopology K.H := TreeSpec.subtype_secondCountable _
instance : TotallyDisconnectedSpace K.Marks := inferInstance
instance instDisconnectedH : TotallyDisconnectedSpace K.H := inferInstance
instance instHausdorffH : T2Space K.H := inferInstance

/-- The map `φ` forgets the marks. -/
def forget (p : K.H) : K.T := p.1.1

/-- The mark in the slot `s` of the vertex `w`. -/
def mark (p : K.H) (w : RWord K.Col) (s : Option K.Col) : Mk := p.1.2 w s

theorem continuous_forget : Continuous (forget (K := K)) := continuous_fst.comp continuous_subtypeVal

theorem continuous_mark (w : RWord K.Col) (s : Option K.Col) : Continuous fun p : K.H => mark p w s :=
  (continuous_apply s).comp ((continuous_apply w).comp (continuous_snd.comp continuous_subtypeVal))

theorem ext_H {p q : K.H} (h1 : forget p = forget q) (h2 : ∀ w s, mark p w s = mark q w s) : p = q :=
  Subtype.ext (Prod.ext h1 (funext fun w => funext fun s => h2 w s))

/-! ### The trees whose marks are infinite -/

/-- The trees with infinite marks. -/
def zset : Set K.H := {p | ∀ w s, mark p w s = ∞}

theorem isClosed_zset : IsClosed (zset (K := K)) := by
  have h1 : (zset (K := K)) = ⋂ w, ⋂ s, {p | mark p w s = ∞} := by ext p; simp only [zset, mem_ofPred_eq, mem_iInter]
  rw [h1]
  exact isClosed_iInter fun w => isClosed_iInter fun s => isClosed_eq (continuous_mark w s) continuous_const

/-- The map `ι` puts infinite marks on a tree. -/
def inf (x : K.T) : K.H := ⟨(x, fun _ _ => ∞), fun _ _ _ => rfl, fun _ _ _ _ _ _ => Or.inl ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

theorem continuous_inf : Continuous (inf (K := K)) := (continuous_id.prodMk continuous_const).subtype_mk _
theorem forget_inf (x : K.T) : forget (inf x) = x := rfl
theorem inf_mem (x : K.T) : inf x ∈ zset (K := K) := fun _ _ => rfl
theorem inf_forget {p : K.H} (hp : p ∈ zset) : inf (forget p) = p := ext_H rfl fun w s => (hp w s).symm
theorem mem_zset_iff {p : K.H} : p ∈ zset ↔ inf (forget p) = p := ⟨inf_forget, fun h => by rw [← h]; exact inf_mem _⟩

/-- **The part with infinite marks is a copy of the space without marks.** -/
def zsetHomeo : (zset (K := K)) ≃ₜ K.T where
  toFun p := forget p.1
  invFun x := ⟨inf x, inf_mem x⟩
  left_inv p := Subtype.ext (inf_forget p.2)
  right_inv x := forget_inf x
  continuous_toFun := continuous_forget.comp continuous_subtypeVal
  continuous_invFun := continuous_inf.subtype_mk _

/-- **If one mark of a tree is infinite, all are.** -/
theorem mem_zset_of {p : K.H} {w : RWord K.Col} {s : Option K.Col} (hs : s ∈ slots (forget p) w) (h : mark p w s = ∞) : p ∈ zset := by
  have hv : ∀ {w s s'}, s ∈ slots (forget p) w → s' ∈ slots (forget p) w → mark p w s = ∞ → mark p w s' = ∞ := fun {w s s'} h1 h2 h3 => by
    by_cases h4 : s = s'
    · rwa [← h4]
    · exact (p.2.near w s h1 s' h2 h4).infty_iff.1 h3
  -- from the vertex to the root
  have h1 : ∀ w, (∃ s ∈ slots (forget p) w, mark p w s = ∞) → ∃ s ∈ slots (forget p) RWord.nil, mark p RWord.nil s = ∞ := by
    intro w
    induction w using Wd.induct with
    | h0 => exact id
    | h1 w c hc ih =>
      rintro ⟨s, hs, h⟩
      have h2 := some_mem_of_last (pres_of_mem hs) hc
      refine ih ⟨some c, ?_, ?_⟩
      · rw [← Wd.neighbor_last hc]; exact some_mem_neighbor h2
      · rw [← Wd.neighbor_last hc]; exact (p.2.edge w c h2).trans (hv hs h2 h)
  -- from the root to every vertex
  have h2 : ∀ w, ∀ s ∈ slots (forget p) w, mark p w s = ∞ := by
    intro w
    induction w using Wd.induct with
    | h0 =>
      obtain ⟨s', hs', h'⟩ := h1 w ⟨s, hs, h⟩
      exact fun s hs => hv hs' hs h'
    | h1 w c hc ih =>
      intro s hs
      have h2 := some_mem_of_last (pres_of_mem hs) hc
      refine hv h2 hs ?_
      have h3 := p.2.edge w c h2
      change mark p _ _ = mark p _ _ at h3
      rw [← h3, Wd.neighbor_last hc]
      exact ih _ (by rw [← Wd.neighbor_last hc]; exact some_mem_neighbor h2)
  intro w s
  by_cases hs : s ∈ slots (forget p) w
  · exact h2 w s hs
  · exact p.2.off w s hs

/-! ### Old edges -/

theorem turn_aux (c : K.Col) {p : K.T × K.Marks} (hp : IsMarked p.1 p.2) (hc : p.1 ∈ act c) :
    IsMarked (K.spec.fullTurn c p.1) fun w => p.2 (w.step c) := by
  refine ⟨fun w s hs => hp.off _ s ?_, fun w s hs s' hs' => hp.near _ s ?_ s' ?_, fun w a ha => ?_⟩
  · rwa [slots_turn hc] at hs
  · rwa [slots_turn hc] at hs
  · rwa [slots_turn hc] at hs'
  · rw [slots_turn hc] at ha
    rw [RWord.step_neighbor_comm]
    exact hp.edge _ a ha

open Classical in
/-- The rerooting map of the color `c`. -/
noncomputable def turnFun (c : K.Col) (p : K.H) : K.H :=
  if h : forget p ∈ act c then ⟨(K.spec.fullTurn c p.1.1, fun w => p.1.2 (w.step c)), turn_aux c p.2 h⟩ else p

theorem turnFun_of_mem {c : K.Col} {p : K.H} (h : forget p ∈ act c) :
    forget (turnFun c p) = K.spec.fullTurn c (forget p) ∧ ∀ w s, mark (turnFun c p) w s = mark p (w.step c) s := by
  classical
  rw [turnFun, dite_eq_left h]; exact ⟨rfl, fun _ _ => rfl⟩

theorem turnFun_of_notMem {c : K.Col} {p : K.H} (h : forget p ∉ act c) : turnFun c p = p := by
  classical
  rw [turnFun, dite_eq_right h]

/-- Forgetting the marks commutes with the rerooting maps. -/
theorem forget_turnFun (c : K.Col) (p : K.H) : forget (turnFun c p) = K.spec.fullTurn c (forget p) := by
  by_cases h : forget p ∈ act c
  · exact (turnFun_of_mem h).1
  · rw [turnFun_of_notMem h]; exact (K.spec.fullTurn_of_not_active c h).symm

theorem turn_mem_act {c : K.Col} {x : K.T} (h : x ∈ act c) : K.spec.fullTurn c x ∈ act c := (pres_turn h _).2 (by
  rw [RWord.step_single_self]; exact pres_nil x)

theorem turnFun_turnFun (c : K.Col) (p : K.H) : turnFun c (turnFun c p) = p := by
  by_cases h : forget p ∈ act c
  · obtain ⟨h1, h2⟩ := turnFun_of_mem h
    have h3 : forget (turnFun c p) ∈ act c := by rw [h1]; exact turn_mem_act h
    obtain ⟨h4, h5⟩ := turnFun_of_mem h3
    refine ext_H ?_ fun w s => ?_
    · rw [h4, h1]; exact (K.spec.fullTurn c).left_inv _
    · rw [h5, h2, RWord.step_invol]
  · rw [turnFun_of_notMem h, turnFun_of_notMem h]

theorem continuous_turnFun (c : K.Col) : Continuous (turnFun (K := K) c) := by
  have hA : IsClopen {p : K.H | forget p ∈ act c} := (isClopen_act c).preimage continuous_forget
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases h : forget p ∈ act c
  · -- near `p` the map is given by one formula
    rw [ContinuousAt, tendsto_subtype_rng]
    have h1 : ContinuousAt (fun q : K.H => ((K.spec.fullTurn c q.1.1, fun w => q.1.2 (w.step c)) : K.T × K.Marks)) p :=
      (((K.spec.fullTurn c).continuous.comp continuous_forget).prodMk (continuous_pi fun w =>
        (continuous_apply _).comp (continuous_snd.comp continuous_subtypeVal))).continuousAt
    have h2 : (fun q : K.H => (turnFun c q).1) =ᶠ[𝓝 p] fun q => ((K.spec.fullTurn c q.1.1, fun w => q.1.2 (w.step c)) : K.T × K.Marks) := by
      filter_upwards [hA.2.mem_nhds h] with q hq
      obtain ⟨h3, h4⟩ := turnFun_of_mem (p := q) hq
      exact Prod.ext h3 (funext fun w => funext fun s => h4 w s)
    exact h1.congr h2.symm
  · refine (continuousAt_id (X := K.H)).congr ?_
    filter_upwards [hA.compl.2.mem_nhds h] with q hq
    exact (turnFun_of_notMem hq).symm

/-- The rerooting map as a homeomorphism. -/
noncomputable def turn (c : K.Col) : K.H ≃ₜ K.H where
  toFun := turnFun c
  invFun := turnFun c
  left_inv := turnFun_turnFun c
  right_inv := turnFun_turnFun c
  continuous_toFun := continuous_turnFun c
  continuous_invFun := continuous_turnFun c

theorem turn_apply (c : K.Col) (p : K.H) : turn c p = turnFun c p := rfl

variable (K) in
/-- **The old edges.** -/
noncomputable def old : Sys K.Col K.H where
  act c := {p | forget p ∈ act c}
  t := turnFun
  inv c := ⟨turnFun_turnFun c, fun p hp => by
    change forget (turnFun c p) ∈ act c
    rw [forget_turnFun]; exact turn_mem_act hp, fun _ hp => turnFun_of_notMem hp⟩

/-- The trees with infinite marks are invariant under the old edges. -/
theorem turnFun_mem_zset {c : K.Col} {p : K.H} : turnFun c p ∈ zset ↔ p ∈ zset := by
  have h1 : ∀ {p : K.H}, p ∈ zset → turnFun c p ∈ zset := fun {p} hp => by
    by_cases h : forget p ∈ act c
    · exact fun w s => by rw [(turnFun_of_mem h).2]; exact hp _ s
    · rwa [turnFun_of_notMem h]
  exact ⟨fun h => by have h2 := h1 h; rwa [turnFun_turnFun] at h2, h1⟩

theorem turnFun_inf (c : K.Col) (x : K.T) : turnFun c (inf x) = inf (K.spec.fullTurn c x) := by
  have h1 := mem_zset_iff.1 (turnFun_mem_zset.2 (inf_mem (K := K) x) : turnFun c (inf x) ∈ zset)
  rw [← h1, forget_turnFun, forget_inf]

end Kind

end Paper11
