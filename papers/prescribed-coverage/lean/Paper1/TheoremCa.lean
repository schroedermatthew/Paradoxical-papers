import Paper1.Choices
import Paper1.TheoremC

/-!
# Paper 1: Theorem C(a), the exact criterion (Sections 2.1 and 2.3)

`PassesTest` is the finite test of Section 2.1. `theoremC_a`, `theoremC_a_finite` and
`theoremC_a_compact` are the three statements of Theorem C(a).
-/

namespace Paper1

open Topology

variable {V ι : Type*} [TopologicalSpace V]

/-! ### Instructions -/

/-- The inverse instruction: the same index with the other sign. -/
def inverseLabel (s : ι × Bool) : ι × Bool := (s.1, !s.2)

theorem inverseLabel_inverseLabel (s : ι × Bool) : inverseLabel (inverseLabel s) = s := by
  obtain ⟨i, _ | _⟩ := s <;> rfl

theorem inverseLabel_ne (s : ι × Bool) : inverseLabel s ≠ s := by
  obtain ⟨i, _ | _⟩ := s
  · exact fun h => Bool.noConfusion (congrArg Prod.snd h)
  · exact fun h => Bool.noConfusion (congrArg Prod.snd h)

/-- The partial map of a signed label: `h i` for `i⁺`, and its inverse for `i⁻`. -/
def signedMap (h : ι → PartialHomeomorph V V) : ι × Bool → V → V
  | (i, true) => h i
  | (i, false) => (h i).symm

theorem signedMap_mem {h : ι → PartialHomeomorph V V} {s : ι × Bool} {x : V}
    (hx : x ∈ signedDom h s) : signedMap h s x ∈ signedDom h (inverseLabel s) := by
  obtain ⟨i, _ | _⟩ := s
  · exact (h i).toPartialEquiv.map_target hx
  · exact (h i).toPartialEquiv.map_source hx

theorem signedMap_signedMap {h : ι → PartialHomeomorph V V} {s : ι × Bool} {x : V}
    (hx : x ∈ signedDom h s) : signedMap h (inverseLabel s) (signedMap h s x) = x := by
  obtain ⟨i, _ | _⟩ := s
  · exact (h i).toPartialEquiv.right_inv hx
  · exact (h i).toPartialEquiv.left_inv hx

theorem signed_act (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) (s : ι × Bool) :
    (signed h hne hLS).act s = signedMap h s := by
  obtain ⟨i, _ | _⟩ := s <;> rfl

/-! ### Testing a partition (Section 2.1) -/

/-- **A partition as in Section 2.1**: nonempty clopen cells, with the list of available signs
constant on each cell. (Mathlib's `Setoid.IsPartition` includes that the cells are not empty.) -/
structure IsCellPartition (h : ι → PartialHomeomorph V V) (𝒬 : Set (Set V)) : Prop where
  partition : Setoid.IsPartition 𝒬
  clopen : ∀ C ∈ 𝒬, IsClopen C
  lists : ∀ C ∈ 𝒬, ∀ x ∈ C, ∀ y ∈ C, {s | x ∈ signedDom h s} = {s | y ∈ signedDom h s}

theorem IsCellPartition.list {h : ι → PartialHomeomorph V V} {𝒬 : Set (Set V)}
    (h𝒬 : IsCellPartition h 𝒬) : ∀ C ∈ 𝒬, ∀ x ∈ C, ∀ s, x ∈ signedDom h s → C ⊆ signedDom h s :=
  fun C hC x hx s hs y hy => (Set.ext_iff.1 (h𝒬.lists C hC x hx y hy) s).1 hs

/-- A vertex of the graph tested on `J`: a cell in `J` with an instruction available on it. -/
def Instruction (h : ι → PartialHomeomorph V V) (J : Finset (Set V)) :=
  {p : Set V × (ι × Bool) // p.1 ∈ J ∧ p.1 ⊆ signedDom h p.2}

/-- **The graph of a test** (Section 2.1): `(C, λ)` is joined to `(D, λ⁻¹)` if `λ(C)` meets `D`. -/
def testGraph (h : ι → PartialHomeomorph V V) (J : Finset (Set V)) :
    SimpleGraph (Instruction h J) :=
  SimpleGraph.fromRel fun p q =>
    q.1.2 = inverseLabel p.1.2 ∧ (signedMap h p.1.2 '' p.1.1 ∩ q.1.1).Nonempty

/-- The condition for an edge is symmetric, and it never joins a vertex to itself. -/
theorem testGraph_adj {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    {p q : Instruction h J} : (testGraph h J).Adj p q ↔
      q.1.2 = inverseLabel p.1.2 ∧ (signedMap h p.1.2 '' p.1.1 ∩ q.1.1).Nonempty := by
  have hsymm : ∀ p q : Instruction h J,
      q.1.2 = inverseLabel p.1.2 ∧ (signedMap h p.1.2 '' p.1.1 ∩ q.1.1).Nonempty →
      p.1.2 = inverseLabel q.1.2 ∧ (signedMap h q.1.2 '' q.1.1 ∩ p.1.1).Nonempty := by
    rintro p q ⟨h1, _, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨by rw [h1, inverseLabel_inverseLabel], x, ⟨_, hy, ?_⟩, hx⟩
    rw [h1]
    exact signedMap_signedMap (p.2.2 hx)
  constructor
  · intro hpq
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hpq).2 with h1 | h1
    · exact h1
    · exact hsymm _ _ h1
  · intro h1
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl h1⟩
    rintro rfl
    exact inverseLabel_ne _ h1.1.symm

/-- A component survives if it does not use any cell twice. -/
def Survives {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    (B : (testGraph h J).ConnectedComponent) : Prop :=
  ∀ p ∈ B.supp, ∀ q ∈ B.supp, p.1.1 = q.1.1 → p = q

/-- **Passing the test on `J`** (Section 2.1): one can select surviving components of the graph so
that each cell in `J` occurs exactly once. -/
def PassesTest (h : ι → PartialHomeomorph V V) (J : Finset (Set V)) : Prop :=
  ∃ 𝒮 : Set (testGraph h J).ConnectedComponent, (∀ B ∈ 𝒮, Survives B) ∧
    ∀ C ∈ J, ∃! p : Instruction h J, p.1.1 = C ∧ (testGraph h J).connectedComponentMk p ∈ 𝒮

/-- A consistent choice of one instruction for each cell in `𝒜`: if `λ` is chosen on `C` and `λ(C)`
meets `D`, then `λ⁻¹` is chosen on `D`. -/
def Consistent (h : ι → PartialHomeomorph V V) (𝒜 : Set (Set V)) (f : 𝒜 → ι × Bool) : Prop :=
  (∀ C : 𝒜, (C : Set V) ⊆ signedDom h (f C)) ∧
    ∀ C D : 𝒜, (signedMap h (f C) '' C ∩ D).Nonempty → f D = inverseLabel (f C)

/-- Selecting components is the same as choosing instructions consistently. -/
theorem passesTest_iff {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    (hJ : ∀ C ∈ J, ∀ x ∈ C, ∀ s, x ∈ signedDom h s → C ⊆ signedDom h s) :
    PassesTest h J ↔ ∃ f, Consistent h (J : Set (Set V)) f := by
  constructor
  · rintro ⟨𝒮, _, h𝒮⟩
    have h1 : ∀ C : (J : Set (Set V)), ∃ p : Instruction h J,
        (p.1.1 = C ∧ (testGraph h J).connectedComponentMk p ∈ 𝒮) ∧
        ∀ q : Instruction h J, q.1.1 = C ∧ (testGraph h J).connectedComponentMk q ∈ 𝒮 → q = p :=
      fun C => h𝒮 C.1 C.2
    choose p hp huniq using h1
    refine ⟨fun C => (p C).1.2, fun C => ?_, fun C D hCD => ?_⟩
    · have h2 := (p C).2.2
      rw [(hp C).1] at h2
      exact h2
    · -- the inverse instruction is available on `D`, and it belongs to the same component
      obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hCD
      have hxC : x ∈ (p C).1.1 := by
        rw [(hp C).1]
        exact hx
      have h2 : (D : Set V) ⊆ signedDom h (inverseLabel (p C).1.2) :=
        hJ D D.2 _ hy _ (signedMap_mem ((p C).2.2 hxC))
      let q : Instruction h J := ⟨(D, inverseLabel (p C).1.2), D.2, h2⟩
      have h3 : (testGraph h J).Adj (p C) q := testGraph_adj.2 ⟨rfl, _, ⟨x, hxC, rfl⟩, hy⟩
      have h4 : q = p D := huniq D q ⟨rfl, by
        rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h3]
        exact (hp C).2⟩
      change (p D).1.2 = _
      rw [← h4]
  · rintro ⟨f, hf, hf'⟩
    let v := fun C : (J : Set (Set V)) => (⟨(C, f C), C.2, hf C⟩ : Instruction h J)
    -- a component that contains a chosen instruction contains only chosen instructions
    have hwalk : ∀ p q : Instruction h J, (testGraph h J).Walk p q →
        p.1.2 = f ⟨p.1.1, p.2.1⟩ → q.1.2 = f ⟨q.1.1, q.2.1⟩ := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p r _ hadj _ ih =>
        intro hp
        obtain ⟨h2, h3⟩ := testGraph_adj.1 hadj
        rw [hp] at h3
        exact ih ((h2.trans (congrArg inverseLabel hp)).trans
          (hf' ⟨p.1.1, p.2.1⟩ ⟨r.1.1, r.2.1⟩ h3).symm)
    have hsupp : ∀ C, ∀ q ∈ ((testGraph h J).connectedComponentMk (v C)).supp,
        q.1.2 = f ⟨q.1.1, q.2.1⟩ := by
      intro C q hq
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hq).symm
      exact hwalk _ _ w rfl
    have hext : ∀ p q : Instruction h J, p.1.1 = q.1.1 → p.1.2 = f ⟨p.1.1, p.2.1⟩ →
        q.1.2 = f ⟨q.1.1, q.2.1⟩ → p = q := by
      rintro ⟨⟨C, s⟩, h1⟩ ⟨⟨D, t⟩, h2⟩ hCD hs ht
      have hCD : C = D := hCD
      subst hCD
      have hst : s = t := Eq.trans hs (Eq.symm ht)
      subst hst
      rfl
    refine ⟨{B | ∃ C, B = (testGraph h J).connectedComponentMk (v C)}, ?_, fun C hC => ?_⟩
    · rintro B ⟨C, rfl⟩ p hp q hq hpq
      exact hext p q hpq (hsupp C p hp) (hsupp C q hq)
    · refine ⟨v ⟨C, hC⟩, ⟨rfl, ⟨C, hC⟩, rfl⟩, ?_⟩
      rintro q ⟨hq, D, hD⟩
      exact hext q (v ⟨C, hC⟩) hq (hsupp D q hD) rfl

/-- A smaller family of cells passes the test if a larger one does. -/
theorem PassesTest.mono {h : ι → PartialHomeomorph V V} {J J' : Finset (Set V)}
    (hJ : ∀ C ∈ J, ∀ x ∈ C, ∀ s, x ∈ signedDom h s → C ⊆ signedDom h s) (hJ' : J' ⊆ J)
    (hT : PassesTest h J) : PassesTest h J' := by
  obtain ⟨f, hf, hf'⟩ := (passesTest_iff hJ).1 hT
  exact (passesTest_iff fun C hC => hJ C (hJ' hC)).2 ⟨fun C => f ⟨C, hJ' C.2⟩,
    fun C => hf ⟨C, hJ' C.2⟩, fun C D => hf' ⟨C, hJ' C.2⟩ ⟨D, hJ' D.2⟩⟩

/-! ### Proof of the exact criterion (Section 2.3) -/

/-- The signed choices of a clopen matching on the whole space. -/
theorem exists_choices {h : ι → PartialHomeomorph V V} {P : ι → Set V}
    (hP : ClopenMatchingOn h Set.univ P) : ∃ c : V → ι × Bool, IsLocallyConstant c ∧
      (∀ x, x ∈ signedDom h (c x)) ∧ ∀ x, c (signedMap h (c x) x) = inverseLabel (c x) := by
  have h1 : ∀ v, ∃ s, v ∈ piece h P s ∧ ∀ t, v ∈ piece h P t → t = s := fun v =>
    hP.unique v (Set.mem_univ v)
  choose c hc huniq using h1
  have hdom : ∀ s v, v ∈ piece h P s → v ∈ signedDom h s := by
    rintro ⟨i, _ | _⟩ v hv
    · obtain ⟨u, hu, rfl⟩ := hv
      exact (h i).toPartialEquiv.map_source (hP.dom i hu)
    · exact hP.dom i hv
  have hinv : ∀ s v, v ∈ piece h P s → signedMap h s v ∈ piece h P (inverseLabel s) := by
    rintro ⟨i, _ | _⟩ v hv
    · obtain ⟨u, hu, rfl⟩ := hv
      change (h i).symm (h i u) ∈ P i
      rw [show (h i).symm (h i u) = u from (h i).toPartialEquiv.left_inv (hP.dom i hu)]
      exact hu
    · exact ⟨v, hv, rfl⟩
  refine ⟨c, (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_, fun v => hdom _ v (hc v),
    fun v => (huniq _ _ (hinv _ v (hc v))).symm⟩
  filter_upwards [(hP.isClopen_piece isClopen_univ (c v)).2.mem_nhds (hc v)] with u hu
  exact (huniq u _ hu).symm

/-- Choices that are constant on each cell are consistent. -/
theorem exists_consistent_of_choices {h : ι → PartialHomeomorph V V} {c : V → ι × Bool}
    (hdom : ∀ x, x ∈ signedDom h (c x)) (hinv : ∀ x, c (signedMap h (c x) x) = inverseLabel (c x))
    {𝒜 : Set (Set V)} (hne : ∀ C ∈ 𝒜, C.Nonempty) (hconst : ∀ C ∈ 𝒜, ∀ x ∈ C, ∀ y ∈ C, c x = c y) :
    ∃ f, Consistent h 𝒜 f := by
  choose a ha using fun C : 𝒜 => hne C C.2
  refine ⟨fun C => c (a C), fun C x hx => ?_, fun C D hCD => ?_⟩
  · have h1 := hdom x
    rw [hconst C C.2 x hx (a C) (ha C)] at h1
    exact h1
  · obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hCD
    have h1 := hinv x
    rw [hconst C C.2 x hx (a C) (ha C)] at h1
    exact (hconst D D.2 _ (ha D) _ hy).trans h1

/-- One consistent choice on a whole partition gives a clopen matching. -/
theorem exists_matching_of_consistent (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {𝒬 : Set (Set V)}
    (h𝒬 : IsCellPartition h 𝒬) {f : 𝒬 → ι × Bool} (hf : Consistent h 𝒬 f) :
    ∃ P, ClopenMatchingOn h Set.univ P := by
  have h1 : ∀ x : V, ∃ C : 𝒬, x ∈ (C : Set V) := fun x => by
    obtain ⟨C, ⟨hC, hx⟩, _⟩ := h𝒬.partition.2 x
    exact ⟨⟨C, hC⟩, hx⟩
  choose cell hcell using h1
  have huniq : ∀ x (C : 𝒬), x ∈ (C : Set V) → cell x = C := fun x C hx =>
    Subtype.ext (Setoid.eq_of_mem_eqv_class h𝒬.partition.2 (cell x).2 (hcell x) C.2 hx)
  have hc : IsClopenMatching (signed h hne hLS) Set.univ fun x => f (cell x) := by
    refine ⟨fun x _ => hf.1 (cell x) (hcell x), fun _ _ => Set.mem_univ _, fun x _ => ?_,
      fun x _ => ?_⟩
    · rw [signed_act]
      exact hf.2 (cell x) (cell _) ⟨_, ⟨x, hcell x, rfl⟩, hcell _⟩
    · filter_upwards [(h𝒬.clopen _ (cell x).2).2.mem_nhds (hcell x)] with u hu
      exact ⟨Set.mem_univ _, congrArg f (huniq u _ hu)⟩
  exact ⟨_, clopenMatchingOn_of_labels h hne hLS hc⟩

/-- **Compactness.** If all finite tests on one partition pass, then there is a consistent choice on
the whole partition. Each cell has finitely many available instructions, and at least one by its own
test. -/
theorem exists_consistent_of_tests {h : ι → PartialHomeomorph V V} (hLS : LS h) {𝒬 : Set (Set V)}
    (h𝒬 : IsCellPartition h 𝒬)
    (htest : ∀ J : Finset (Set V), (J : Set (Set V)) ⊆ 𝒬 → PassesTest h J) :
    ∃ f, Consistent h 𝒬 f := by
  classical
  -- the finite set of instructions on a cell
  let β : 𝒬 → Type _ := fun C => {s : ι × Bool // (C : Set V) ⊆ signedDom h s}
  haveI : ∀ C, Finite (β C) := fun C => by
    obtain ⟨x, hx⟩ := Setoid.nonempty_of_mem_partition h𝒬.partition C.2
    have h2 : {s : ι × Bool | (C : Set V) ⊆ signedDom h s}.Finite :=
      (hLS x).1.subset fun s hs => hs hx
    exact h2.to_subtype
  -- a consistent choice on finitely many cells
  have hfin : ∀ J : Finset 𝒬, ∃ f : ((J.image Subtype.val : Finset (Set V)) : Set (Set V)) → ι × Bool,
      Consistent h _ f := fun J => by
    have hJ : ((J.image Subtype.val : Finset (Set V)) : Set (Set V)) ⊆ 𝒬 := by
      intro C hC
      obtain ⟨D, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
      exact D.2
    exact (passesTest_iff fun C hC => h𝒬.list C (hJ hC)).1 (htest _ hJ)
  have hmem : ∀ (J : Finset 𝒬) (C : 𝒬), C ∈ J →
      (C : Set V) ∈ ((J.image Subtype.val : Finset (Set V)) : Set (Set V)) :=
    fun J C hC => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hC)
  haveI : ∀ C, Nonempty (β C) := fun C => by
    obtain ⟨f, hf⟩ := hfin {C}
    exact ⟨⟨_, hf.1 ⟨C, hmem {C} C (Finset.mem_singleton_self C)⟩⟩⟩
  obtain ⟨f, hf⟩ := exists_choice_of_finite (β := β)
    (fun C D s t => (signedMap h s.1 '' (C : Set V) ∩ D).Nonempty → t.1 = inverseLabel s.1)
    fun J => by
      obtain ⟨f, hf⟩ := hfin J
      refine ⟨fun C => if hC : C ∈ J then ⟨f ⟨C, hmem J C hC⟩, hf.1 ⟨C, hmem J C hC⟩⟩
        else Classical.arbitrary _,
        fun C hC D hD hCD => ?_⟩
      simp only [dif_pos hC, dif_pos hD] at hCD ⊢
      exact hf.2 ⟨C, hmem J C hC⟩ ⟨D, hmem J D hD⟩ hCD
  exact ⟨fun C => (f C).1, fun C => (f C).2, fun C D hCD => hf C D hCD⟩

/-- **Theorem C(a) (exact criterion).** A clopen matching exists on `V` exactly when some partition
into nonempty clopen cells, with the list of available signs constant on each cell, passes every
finite test on its cells. -/
theorem theoremC_a (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x)
    (hLS : LS h) : (∃ P, ClopenMatchingOn h Set.univ P) ↔
      ∃ 𝒬 : Set (Set V), IsCellPartition h 𝒬 ∧
        ∀ J : Finset (Set V), (J : Set (Set V)) ⊆ 𝒬 → PassesTest h J := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨c, hc, hdom, hinv⟩ := exists_choices hP
    -- the cells are the sets on which the choice and the list are constant
    have hlist : IsLocallyConstant fun x => {s | x ∈ signedDom h s} :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x => (hLS x).2
    have hφ := hc.prodMk hlist
    have h𝒬 : IsCellPartition h
        (Setoid.ker fun x => (c x, {s | x ∈ signedDom h s})).classes := by
      refine ⟨Setoid.isPartition_classes _, ?_, ?_⟩
      · rintro _ ⟨y, rfl⟩
        exact hφ.isClopen_fiber _
      · rintro _ ⟨y, rfl⟩ x hx z hz
        exact (congrArg Prod.snd (show _ = _ from hx)).trans
          (congrArg Prod.snd (show _ = _ from hz)).symm
    refine ⟨_, h𝒬, fun J hJ => (passesTest_iff fun C hC => h𝒬.list C (hJ hC)).2 ?_⟩
    refine exists_consistent_of_choices hdom hinv
      (fun C hC => Setoid.nonempty_of_mem_partition h𝒬.partition (hJ hC)) fun C hC x hx y hy => ?_
    obtain ⟨z, rfl⟩ := hJ hC
    exact (congrArg Prod.fst (show _ = _ from hx)).trans
      (congrArg Prod.fst (show _ = _ from hy)).symm
  · rintro ⟨𝒬, h𝒬, htest⟩
    obtain ⟨f, hf⟩ := exists_consistent_of_tests hLS h𝒬 htest
    exact exists_matching_of_consistent h hne hLS h𝒬 hf

/-- **Theorem C(a), finite partitions.** For a finite partition it is enough to test the entire
partition: if it passes, there is a clopen matching, and every smaller test passes too. -/
theorem theoremC_a_finite (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {𝒬 : Finset (Set V)}
    (h𝒬 : IsCellPartition h (𝒬 : Set (Set V))) :
    (PassesTest h 𝒬 ↔ ∀ J ⊆ 𝒬, PassesTest h J) ∧
      (PassesTest h 𝒬 → ∃ P, ClopenMatchingOn h Set.univ P) := by
  refine ⟨⟨fun hT J hJ => hT.mono h𝒬.list hJ, fun hT => hT 𝒬 Finset.Subset.rfl⟩, fun hT => ?_⟩
  obtain ⟨f, hf⟩ := (passesTest_iff h𝒬.list).1 hT
  exact exists_matching_of_consistent h hne hLS h𝒬 hf

/-- **Theorem C(a), compact metric spaces.** Take finite partitions as in Section 2.1 whose largest
cell diameters tend to zero. A clopen matching exists exactly when some level passes, and then all
but finitely many levels pass. -/
theorem theoremC_a_compact {V ι : Type*} [MetricSpace V] [CompactSpace V]
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (𝒬 : ℕ → Finset (Set V)) (h𝒬 : ∀ n, IsCellPartition h (𝒬 n : Set (Set V)))
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ C ∈ 𝒬 n, Metric.diam C < ε) :
    ((∃ P, ClopenMatchingOn h Set.univ P) ↔ ∃ n, PassesTest h (𝒬 n)) ∧
      ((∃ P, ClopenMatchingOn h Set.univ P) → ∃ N, ∀ n ≥ N, PassesTest h (𝒬 n)) := by
  have key : (∃ P, ClopenMatchingOn h Set.univ P) → ∃ N, ∀ n ≥ N, PassesTest h (𝒬 n) := by
    rintro ⟨P, hP⟩
    obtain ⟨c, hc, hdom, hinv⟩ := exists_choices hP
    -- points at distance less than `δ` have the same instruction
    obtain ⟨δ, hδ, hδc⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := V))
      (c := fun s => {x | c x = s}) (fun s => hc.isOpen_fiber s)
      fun x _ => Set.mem_iUnion.2 ⟨c x, rfl⟩
    obtain ⟨N, hN⟩ := hmesh δ hδ
    refine ⟨N, fun n hn => (passesTest_iff (h𝒬 n).list).2 ?_⟩
    refine exists_consistent_of_choices hdom hinv
      (fun C hC => Setoid.nonempty_of_mem_partition (h𝒬 n).partition hC) fun C hC x hx y hy => ?_
    obtain ⟨s, hs⟩ := hδc x (Set.mem_univ x)
    have h1 : c x = s := hs (Metric.mem_ball_self hδ)
    have h2 : c y = s := hs ((Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset (Set.subset_univ C)) hy hx).trans_lt (hN n hn C hC))
    exact h1.trans h2.symm
  refine ⟨⟨fun hP => ?_, ?_⟩, key⟩
  · obtain ⟨N, hN⟩ := key hP
    exact ⟨N, hN N le_rfl⟩
  · rintro ⟨n, hn⟩
    exact (theoremC_a_finite h hne hLS (h𝒬 n)).2 hn

/-- Sequences as in Theorem C(a) exist on every compact metric space with a clopen base. -/
theorem exists_refining_partitions {V ι : Type*} [MetricSpace V] [CompactSpace V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hLS : LS h) :
    ∃ 𝒬 : ℕ → Finset (Set V), (∀ n, IsCellPartition h (𝒬 n : Set (Set V))) ∧
      (∀ n, ∀ C ∈ 𝒬 (n + 1), ∃ D ∈ 𝒬 n, C ⊆ D) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ C ∈ 𝒬 n, Metric.diam C < ε := by
  classical
  -- a finite cover by small clopen sets on which the list is constant
  have h1 : ∀ n : ℕ, ∃ 𝒞 : Finset (Set V), (∀ C ∈ 𝒞, IsClopen C ∧ ∀ x ∈ C, ∀ y ∈ C,
      dist x y ≤ 1 / ((n : ℝ) + 1) ∧ {s | x ∈ signedDom h s} = {s | y ∈ signedDom h s}) ∧
      ∀ x, ∃ C ∈ 𝒞, x ∈ C := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 := by positivity
    have h2 : ∀ x : V, ∃ C, IsClopen C ∧ x ∈ C ∧ ∀ y ∈ C,
        dist y x < 1 / ((n : ℝ) + 1) / 2 ∧ {s | y ∈ signedDom h s} = {s | x ∈ signedDom h s} := by
      intro x
      obtain ⟨C, hC, hxC, hCO⟩ := hbase.mem_nhds_iff.1
        (Filter.inter_mem (Metric.ball_mem_nhds x hn) (hLS x).2)
      exact ⟨C, hC, hxC, fun y hy => hCO hy⟩
    choose C hC hxC hCd using h2
    obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover C fun x _ => (hC x).2.mem_nhds (hxC x)
    refine ⟨t.image C, fun D hD => ?_, fun x => ?_⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hD
      refine ⟨hC z, fun x hx y hy => ⟨?_, (hCd z x hx).2.trans (hCd z y hy).2.symm⟩⟩
      have h3 := dist_triangle_right x y z
      have h4 := (hCd z x hx).1
      have h5 := (hCd z y hy).1
      linarith
    · obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
      exact ⟨C z, Finset.mem_image_of_mem _ hz, hxz⟩
  choose 𝒞 h𝒞 hcov using h1
  -- two points are in the same cell if they lie in the same members of the first covers
  let 𝒟 : ℕ → Finset (Set V) := fun n => (Finset.range (n + 1)).biUnion 𝒞
  have h𝒟 : ∀ n, ∀ C ∈ 𝒟 n, IsClopen C := by
    intro n C hC
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hC
    exact (h𝒞 k C hk).1
  have h𝒞𝒟 : ∀ n, 𝒞 n ⊆ 𝒟 n := fun n C hC =>
    Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), hC⟩
  have h𝒟mono : ∀ n, 𝒟 n ⊆ 𝒟 (n + 1) := by
    intro n C hC
    obtain ⟨k, hk, hC⟩ := Finset.mem_biUnion.1 hC
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 ((Finset.mem_range.1 hk).trans
      (Nat.lt_succ_self _)), hC⟩
  let φ : ℕ → V → Finset (Set V) := fun n x => (𝒟 n).filter fun C => x ∈ C
  have hφ : ∀ n x y, φ n x = φ n y ↔ ∀ C ∈ 𝒟 n, x ∈ C ↔ y ∈ C := by
    intro n x y
    constructor
    · intro h2 C hC
      have h3 := Finset.ext_iff.1 h2 C
      simp only [φ, Finset.mem_filter] at h3
      exact ⟨fun hx => (h3.1 ⟨hC, hx⟩).2, fun hy => (h3.2 ⟨hC, hy⟩).2⟩
    · exact fun h2 => Finset.filter_congr h2
  have hφc : ∀ n, IsLocallyConstant (φ n) := by
    intro n
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have h2 : ∀ᶠ u in 𝓝 x, ∀ C ∈ 𝒟 n, (u ∈ C ↔ x ∈ C) :=
      (Filter.eventually_all_finset (𝒟 n)).2 fun C hC => eventually_mem_iff (h𝒟 n C hC) x
    filter_upwards [h2] with u hu
    exact (hφ n u x).2 hu
  have hfin : ∀ n, (Setoid.ker (φ n)).classes.Finite := by
    intro n
    refine ((𝒟 n).powerset.finite_toSet.image fun F => {x | φ n x = F}).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨φ n y, Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), rfl⟩
  have hcell : ∀ n, ∀ C ∈ (Setoid.ker (φ n)).classes, ∀ x ∈ C, ∀ y ∈ C,
      dist x y ≤ 1 / ((n : ℝ) + 1) ∧ {s | x ∈ signedDom h s} = {s | y ∈ signedDom h s} := by
    rintro n _ ⟨z, rfl⟩ x hx y hy
    obtain ⟨C, hC, hxC⟩ := hcov n x
    have hxy : φ n x = φ n y := (show φ n x = φ n z from hx).trans (show φ n y = φ n z from hy).symm
    exact (h𝒞 n C hC).2 x hxC y (((hφ n x y).1 hxy C (h𝒞𝒟 n hC)).1 hxC)
  refine ⟨fun n => (hfin n).toFinset, fun n => ?_, fun n C hC => ?_, fun ε hε => ?_⟩
  · rw [Set.Finite.coe_toFinset]
    refine ⟨Setoid.isPartition_classes _, ?_, fun C hC x hx y hy => (hcell n C hC x hx y hy).2⟩
    rintro _ ⟨y, rfl⟩
    exact (hφc n).isClopen_fiber _
  · obtain ⟨y, rfl⟩ := (hfin (n + 1)).mem_toFinset.1 hC
    refine ⟨{x | φ n x = φ n y}, (hfin n).mem_toFinset.2 ⟨y, rfl⟩, fun x hx => ?_⟩
    have hx : φ (n + 1) x = φ (n + 1) y := hx
    exact (hφ n x y).2 fun C hC => (hφ (n + 1) x y).1 hx C (h𝒟mono n hC)
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn C hC => lt_of_le_of_lt ?_ hN⟩
    refine (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
      (hcell n C ((hfin n).mem_toFinset.1 hC) x hx y hy).1).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith)

end Paper1
