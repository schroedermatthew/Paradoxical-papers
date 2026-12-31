import Paper7.StonePorts

/-! # Paper 7 §2.3. A two-copy target gives a clopen partial pairing

A port is paired exactly when the opposite bit at its target occurs
in the image of the original packing. The image is open by translating
a clopen neighborhood with constant label. Compactness makes it closed.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Stone.PortPacking

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {B : Set X} {i j : ℕ}

abbrev Vertex (B : Set X) (i : ℕ) := ↥B × Fin i
abbrev End (B : Set X) (i : ℕ) := Vertex B i × Fin 3

def enter (a : End B i) : X × Fin (3*i) :=
  (a.1.1.val,finProdFinEquiv (a.2,a.1.2))

theorem enter_cont : Continuous (enter (B := B) (i := i)) :=
  (continuous_subtypeVal.comp continuous_fst.fst).prodMk
    ((continuous_of_discreteTopology (f := finProdFinEquiv)).comp
      (continuous_snd.prodMk continuous_fst.snd))

omit [TopologicalSpace X] in
theorem enter_mem (a : End B i) : enter a ∈ B ×ˢ (univ : Set (Fin (3*i))) :=
  ⟨a.1.1.property,mem_univ _⟩

omit [TopologicalSpace X] in
theorem enter_inj : Injective (enter (B := B) (i := i)) := by
  intro a b e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  obtain ⟨m,n⟩ := Prod.mk.inj (finProdFinEquiv.injective k)
  exact Prod.ext (Prod.ext (Subtype.ext h) n) m

def parts (l : Code G X (3*i) (2*j)) (a : End B i) : G × Fin j × Bool :=
  let u : Fin 2 × Fin j := finProdFinEquiv.symm (l (enter a)).2
  ((l (enter a)).1,u.2,finTwoEquiv u.1)

/-- The tagged injection with its output tag split into a target and a bit. -/
structure Data (G : Type) [Group G] [MulAction G X] (B : Set X) (i j : ℕ) where
  label : End B i → G × Fin j × Bool
  lc : IsLocallyConstant label
  lands : ∀ a, (label a).1 • a.1.1.val ∈ B
  inj : Injective (fun a => ((label a).1 • a.1.1.val,(label a).2))

theorem data_of_pack (h : Pack G B (3*i) (2*j)) : Nonempty (Data G B i j) := by
  obtain ⟨l,c,m,u⟩ := h
  refine ⟨parts l,?_,fun a => (m (enter_mem a)).1,?_⟩
  · exact (c.comp_continuous enter_cont).comp fun t =>
      (t.1,(finProdFinEquiv.symm t.2).2,finTwoEquiv (finProdFinEquiv.symm t.2).1)
  · intro a b e
    obtain ⟨x,t⟩ := Prod.mk.inj e
    obtain ⟨tag,bit⟩ := Prod.mk.inj t
    apply enter_inj
    apply u (enter_mem _) (enter_mem _)
    exact Prod.ext x (finProdFinEquiv.symm.injective
      (Prod.ext (finTwoEquiv.injective bit) tag))

namespace Data
variable (A : Data G B i j)

def target (a : End B i) : X × Fin j × Bool :=
  ((A.label a).1 • a.1.1.val,(A.label a).2)

def other (a : End B i) : X × Fin j × Bool :=
  ((A.target a).1,(A.target a).2.1,!(A.target a).2.2)

def Meets (a b : End B i) : Prop := A.target b = A.other a

theorem symmetric {a b : End B i} (e : A.Meets a b) : A.Meets b a := by
  unfold Meets at *
  rw [other,e]
  simp [other]

theorem continuous_target [ContinuousConstSMul G X] : Continuous A.target := by
  refine Continuous.prodMk ?_ (A.lc.comp Prod.snd).continuous
  rw [continuous_iff_continuousAt]
  intro a
  have c : Continuous (fun p : End B i => p.1.1.val) :=
    continuous_subtypeVal.comp continuous_fst.fst
  apply (c.const_smul (A.label a).1).continuousAt.congr
  filter_upwards [A.lc.eventually_eq a] with p hp
  change (A.label a).1 • p.1.1.val = (A.label p).1 • p.1.1.val
  rw [hp]

theorem continuous_other [ContinuousConstSMul G X] : Continuous A.other :=
  A.continuous_target.fst.prodMk
    (A.lc.comp (fun t => (t.2.1,!t.2.2))).continuous

theorem open_target [ContinuousConstSMul G X] (h : IsOpen B) : IsOpenMap A.target := by
  intro U hu
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨a,ha,rfl⟩
  let F : Set (End B i) := U ∩ {p | A.label p = A.label a}
  let base : End B i → X := fun p => p.1.1.val
  have op : IsOpenMap base := h.isOpenMap_subtypeVal.comp (isOpenMap_fst.comp isOpenMap_fst)
  have of' : IsOpen F := hu.inter (A.lc.isOpen_fiber _)
  have o := (isOpenMap_smul (A.label a).1 _ (op F of')).prod
    (isOpen_discrete ({(A.label a).2} : Set (Fin j × Bool)))
  refine ⟨_,?_,o,⟨⟨a.1.1.val,⟨a,⟨ha,rfl⟩,rfl⟩,rfl⟩,rfl⟩⟩
  rintro ⟨x,b⟩ ⟨⟨y,⟨p,⟨hp,he⟩,rfl⟩,rfl⟩,hb⟩
  change b = (A.label a).2 at hb
  change A.label p = A.label a at he
  exact ⟨p,hp,by rw [target,he,hb]⟩

def Used (a : End B i) := A.other a ∈ range A.target

def mate (a : End B i) : End B i := if h : A.Used a then h.choose else a

theorem paired {a : End B i} (h : A.Used a) : A.Meets a (A.mate a) := by
  rw [mate,dite_eq_left h]
  exact h.choose_spec

theorem match_of {a b : End B i} (e : A.Meets a b) : A.Used a ∧ A.mate a = b := by
  have h : A.Used a := ⟨b,e⟩
  exact ⟨h,A.inj ((A.paired h).trans e.symm)⟩

theorem reverse {a : End B i} (h : A.Used a) :
    A.Used (A.mate a) ∧ A.mate (A.mate a) = a := A.match_of (A.symmetric (A.paired h))

variable [ContinuousConstSMul G X] [T2Space X] [CompactSpace ↥B]

theorem used_clopen (h : IsOpen B) : IsClopen {a | A.Used a} := by
  have r : IsClopen (range A.target) :=
    ⟨(isCompact_range A.continuous_target).isClosed,(A.open_target h).isOpen_range⟩
  exact r.preimage A.continuous_other

theorem mate_cont (h : IsOpen B) : Continuous A.mate := by
  rw [continuous_def]
  intro U hu
  have e : A.mate ⁻¹' U =
      A.other ⁻¹' (A.target '' U) ∪ ({a | A.Used a}ᶜ ∩ U) := by
    ext a
    constructor
    · intro ha
      by_cases k : A.Used a
      · exact Or.inl ⟨_,ha,A.paired k⟩
      · have eq : A.mate a = a := dite_eq_right k
        exact Or.inr ⟨k,eq ▸ (show A.mate a ∈ U from ha)⟩
    · rintro (⟨b,hb,e⟩|⟨ha,hb⟩)
      · change A.mate a ∈ U
        rwa [(A.match_of e).2]
      · change A.mate a ∈ U
        rwa [mate,dite_eq_right (show ¬A.Used a from ha)]
  rw [e]
  exact ((A.open_target h _ hu).preimage A.continuous_other).union
    ((A.used_clopen h).isClosed.isOpen_compl.inter hu)

theorem used_lc (h : IsOpen B) : IsLocallyConstant (fun a => decide (A.Used a)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  by_cases ha : A.Used a
  · exact ⟨_,(A.used_clopen h).isOpen,ha,fun b hb =>
      by rw [decide_eq_true (show A.Used b from hb),decide_eq_true ha]⟩
  · exact ⟨_,(A.used_clopen h).isClosed.isOpen_compl,ha,fun b hb =>
      by rw [decide_eq_false (show ¬A.Used b from hb),decide_eq_false ha]⟩

end Data
end Paper7.Stone.PortPacking
