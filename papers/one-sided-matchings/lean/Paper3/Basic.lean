import Paper3.ColorGraph

/-!
# Paper 3, §1.1–§1.2: Copy matchings, six spectra, invariant probabilities, and admissibility

Defines `k`-copy instructions (`Inst`), `IsMatching`, `CoversSide`, `IsPerfect`, the six matching
spectra (`clopenPerfect`, `clopenSide`, `borelPerfect`, `borelSide`, `bairePerfect`, `baireSide`),
finitely additive invariant probabilities on clopens (`InvariantProb`, `HasInvariantProb`,
`HasFullSupportInvariantProb`), numerical semigroups, and the admissibility conditions
`AdmissibleFive` (Theorem 1) and `AdmissibleFiveWeak` (Theorem 8).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I)

/-! ### `k`-copy instructions, matchings, and the six spectra (§1.1–§1.2) -/

/-- A `k`-copy instruction table: at vertex `x` and copy `r : Fin k`, gives `none` (unused)
or `some (i, r')` (matched along color `i` to copy `r'` of `turn i x`). -/
abbrev Inst (V I : Type*) (k : ℕ) := V → Fin k → Option (I × Fin k)

/-- Agreement of instructions at both ends of every used edge (§1.1). -/
def IsMatching (k : ℕ) (inst : Inst V I k) : Prop :=
  ∀ x r i r', inst x r = some (i, r') →
    x ∈ G.active i ∧ inst (G.turn i x) r' = some (i, r)

/-- A `k`-copy matching covering side `s` (§1.1). -/
def CoversSide (s : Bool) (k : ℕ) (inst : Inst V I k) : Prop :=
  G.IsMatching k inst ∧ ∀ x r, G.side x = s → (inst x r).isSome

/-- A `k`-copy perfect matching (§1.1). -/
def IsPerfect (k : ℕ) (inst : Inst V I k) : Prop :=
  G.IsMatching k inst ∧ ∀ x r, (inst x r).isSome

theorem isPerfect_iff_covers_both (k : ℕ) (inst : Inst V I k) :
    G.IsPerfect k inst ↔ G.CoversSide false k inst ∧ G.CoversSide true k inst := by
  constructor
  · rintro ⟨hm, hcov⟩
    exact ⟨⟨hm, fun x r _ => hcov x r⟩, ⟨hm, fun x r _ => hcov x r⟩⟩
  · rintro ⟨⟨hm, h0⟩, ⟨_, h1⟩⟩
    refine ⟨hm, fun x r => ?_⟩
    cases h : G.side x
    · exact h0 x r h
    · exact h1 x r h

/-- A matching covering side `s` induces an injection from `k V_s` into `k V_{!s}` along edges. -/
theorem CoversSide.exists_inj {s : Bool} {k : ℕ} {inst : Inst V I k}
    (h : G.CoversSide s k inst) :
    ∃ φ : G.sideSet s × Fin k → G.sideSet (!s) × Fin k,
      Function.Injective φ ∧
      ∀ p, G.toSimpleGraph.Adj p.1.1 (φ p).1.1 := by
  have hex : ∀ p : G.sideSet s × Fin k, ∃ i r', inst p.1.1 p.2 = some (i, r') := fun p => by
    obtain ⟨ir, hir⟩ := Option.isSome_iff_exists.mp (h.2 p.1.1 p.2 p.1.2)
    exact ⟨ir.1, ir.2, hir⟩
  choose iFun rFun hspec using hex
  refine ⟨fun p => ⟨⟨G.turn (iFun p) p.1.1, ?_⟩, rFun p⟩, ?_, ?_⟩
  · have ha := (h.1 p.1.1 p.2 (iFun p) (rFun p) (hspec p)).1
    simp only [sideSet, Set.mem_ofPred_eq, G.changes _ _ ha]
    rw [show G.side p.1.1 = s from p.1.2]
  · intro p q hpq
    have hval : G.turn (iFun p) p.1.1 = G.turn (iFun q) q.1.1 :=
      congrArg (fun z => z.1.1) hpq
    have hr : rFun p = rFun q := congrArg Prod.snd hpq
    have hp := h.1 p.1.1 p.2 (iFun p) (rFun p) (hspec p)
    have hq := h.1 q.1.1 q.2 (iFun q) (rFun q) (hspec q)
    rw [hval, hr] at hp
    have heq := hp.2.symm.trans hq.2
    injection heq with hir
    obtain ⟨hi, hr2⟩ := Prod.mk.inj hir
    have hx : p.1.1 = q.1.1 := by
      have := congrArg (G.turn (iFun p)) hval
      rwa [G.invol, hi, G.invol] at this
    exact Prod.ext (Subtype.ext hx) hr2
  · intro p
    exact ⟨iFun p, (h.1 p.1.1 p.2 (iFun p) (rFun p) (hspec p)).1, rfl⟩

/-- Converse to `CoversSide.exists_inj` (§1.1): any injection `φ : k V_s → k V_{!s}` along edges
of `G` arises from an agreeing instruction table covering side `s`. -/
theorem CoversSide.ofInj {s : Bool} {k : ℕ}
    (φ : G.sideSet s × Fin k → G.sideSet (!s) × Fin k)
    (hinj : Function.Injective φ)
    (hadj : ∀ p, G.toSimpleGraph.Adj p.1.1 (φ p).1.1) :
    ∃ inst : Inst V I k, G.CoversSide s k inst ∧
      ∀ p : G.sideSet s × Fin k,
        ∃ i, inst p.1.1 p.2 = some (i, (φ p).2) ∧ G.turn i p.1.1 = (φ p).1.1 := by
  have hcol : ∀ p : G.sideSet s × Fin k, ∃ i, p.1.1 ∈ G.active i ∧ G.turn i p.1.1 = (φ p).1.1 :=
    fun p => hadj p
  choose col hact hturn using hcol
  let inst : Inst V I k := fun x r =>
    if hs : G.side x = s then
      some (col (⟨x, hs⟩, r), (φ (⟨x, hs⟩, r)).2)
    else if hpre : ∃ p : G.sideSet s × Fin k, φ p = (⟨x, by cases h : G.side x <;> cases s <;> simp_all [sideSet]⟩, r) then
      let p := Classical.choose hpre
      some (col p, p.2)
    else none
  have hmatch : G.IsMatching k inst := by
    intro x r i r' heq
    by_cases hs : G.side x = s
    · simp only [inst, hs, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      set p : G.sideSet s × Fin k := (⟨x, hs⟩, r)
      have hy_side : G.side (G.turn (col p) x) ≠ s := by
        rw [G.changes (col p) x (hact p), hs]; cases s <;> decide
      have hy_mem : G.turn (col p) x = (φ p).1.1 := hturn p
      have hpre : ∃ q : G.sideSet s × Fin k,
          φ q = (⟨G.turn (col p) x, by cases h : G.side (G.turn (col p) x) <;> cases s <;> simp_all [sideSet]⟩, (φ p).2) :=
        ⟨p, Prod.ext (Subtype.ext hy_mem.symm) rfl⟩
      refine ⟨hact p, ?_⟩
      simp only [inst, hy_side, ↓reduceDIte, hpre]
      have hq : Classical.choose hpre = p :=
        hinj ((Classical.choose_spec hpre).trans (Prod.ext (Subtype.ext hy_mem) rfl))
      rw [hq]
    · simp only [inst, hs, ↓reduceDIte] at heq
      split_ifs at heq with hpre
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        set p := Classical.choose hpre
        have hp := Classical.choose_spec hpre
        have hx_eq : (φ p).1.1 = x := congrArg (fun z => z.1.1) hp
        have hr_eq : (φ p).2 = r := congrArg Prod.snd hp
        have hturn_p : G.turn (col p) p.1.1 = x := (hturn p).trans hx_eq
        have hx_act : x ∈ G.active (col p) := hturn_p ▸ G.stays (col p) p.1.1 (hact p)
        have hback : G.turn (col p) x = p.1.1 := by rw [← hturn_p, G.invol]
        refine ⟨hx_act, ?_⟩
        have hps : G.side p.1.1 = s := p.1.2
        rw [hback]
        simp only [inst, hps, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
        exact ⟨trivial, hr_eq⟩
  refine ⟨inst, ⟨hmatch, fun x r hs => by simp [inst, hs]⟩, fun p =>
    ⟨col p, by simp [inst, show G.side p.1.1 = s from p.1.2], hturn p⟩⟩

/-- Converse to `IsPerfect.exists_bij` (§1.1): any bijection `φ : k V₀ ≃ k V₁` along edges of `G`
arises from an agreeing perfect matching instruction table. -/
theorem IsPerfect.ofBij {k : ℕ}
    (φ : G.sideSet false × Fin k ≃ G.sideSet true × Fin k)
    (hadj : ∀ p, G.toSimpleGraph.Adj p.1.1 (φ p).1.1) :
    ∃ inst : Inst V I k, G.IsPerfect k inst ∧
      ∀ p : G.sideSet false × Fin k,
        ∃ i, inst p.1.1 p.2 = some (i, (φ p).2) ∧ G.turn i p.1.1 = (φ p).1.1 := by
  obtain ⟨inst, hcov0, hmap⟩ := CoversSide.ofInj G φ φ.injective hadj
  refine ⟨inst, (G.isPerfect_iff_covers_both k inst).mpr ⟨hcov0, hcov0.1, fun y r hy => ?_⟩, hmap⟩
  let p := φ.symm (⟨y, hy⟩, r)
  obtain ⟨i, hi, hturn⟩ := hmap p
  have hp : φ p = (⟨y, hy⟩, r) := φ.apply_symm_apply _
  have h1 : G.turn i p.1.1 = y := hturn.trans (congrArg (fun z => z.1.1) hp)
  have h2 : (φ p).2 = r := congrArg Prod.snd hp
  rw [h2] at hi
  have hsym := (hcov0.1 p.1.1 p.2 i r hi).2
  rw [h1] at hsym
  simp [hsym]

/-- A perfect matching induces a bijection between `k V₀` and `k V₁` along edges. -/
theorem IsPerfect.exists_bij {k : ℕ} {inst : Inst V I k} (h : G.IsPerfect k inst) :
    ∃ φ : G.sideSet false × Fin k ≃ G.sideSet true × Fin k,
      ∀ p, G.toSimpleGraph.Adj p.1.1 (φ p).1.1 := by
  have hcov0 : G.CoversSide false k inst := (G.isPerfect_iff_covers_both k inst).mp h |>.1
  have hcov1 : G.CoversSide true k inst := (G.isPerfect_iff_covers_both k inst).mp h |>.2
  have hex : ∀ x r, ∃ i r', inst x r = some (i, r') := fun x r => by
    obtain ⟨ir, hir⟩ := Option.isSome_iff_exists.mp (h.2 x r)
    exact ⟨ir.1, ir.2, hir⟩
  choose iFun rFun hspec using hex
  let toF (p : G.sideSet false × Fin k) : G.sideSet true × Fin k :=
    ⟨⟨G.turn (iFun p.1.1 p.2) p.1.1, by
      have ha := (h.1 _ _ _ _ (hspec p.1.1 p.2)).1
      simp [sideSet, G.changes _ _ ha, show G.side p.1.1 = false from p.1.2]⟩, rFun p.1.1 p.2⟩
  let invF (q : G.sideSet true × Fin k) : G.sideSet false × Fin k :=
    ⟨⟨G.turn (iFun q.1.1 q.2) q.1.1, by
      have ha := (h.1 _ _ _ _ (hspec q.1.1 q.2)).1
      simp [sideSet, G.changes _ _ ha, show G.side q.1.1 = true from q.1.2]⟩, rFun q.1.1 q.2⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, fun p => ⟨iFun p.1.1 p.2, (h.1 _ _ _ _ (hspec p.1.1 p.2)).1, rfl⟩⟩
  · intro p
    have hp := h.1 _ _ _ _ (hspec p.1.1 p.2)
    have hq := hspec (G.turn (iFun p.1.1 p.2) p.1.1) (rFun p.1.1 p.2)
    have heq := hq.symm.trans hp.2
    injection heq with hir
    have hi : iFun (G.turn (iFun p.1.1 p.2) p.1.1) (rFun p.1.1 p.2) = iFun p.1.1 p.2 :=
      congrArg Prod.fst hir
    have hr : rFun (G.turn (iFun p.1.1 p.2) p.1.1) (rFun p.1.1 p.2) = p.2 :=
      congrArg Prod.snd hir
    apply Prod.ext
    · apply Subtype.ext
      show G.turn (iFun (G.turn (iFun p.1.1 p.2) p.1.1) (rFun p.1.1 p.2))
        (G.turn (iFun p.1.1 p.2) p.1.1) = p.1.1
      rw [hi, G.invol]
    · exact hr
  · intro q
    have hq := h.1 _ _ _ _ (hspec q.1.1 q.2)
    have hp := hspec (G.turn (iFun q.1.1 q.2) q.1.1) (rFun q.1.1 q.2)
    have heq := hp.symm.trans hq.2
    injection heq with hir
    have hi : iFun (G.turn (iFun q.1.1 q.2) q.1.1) (rFun q.1.1 q.2) = iFun q.1.1 q.2 :=
      congrArg Prod.fst hir
    have hr : rFun (G.turn (iFun q.1.1 q.2) q.1.1) (rFun q.1.1 q.2) = q.2 :=
      congrArg Prod.snd hir
    apply Prod.ext
    · apply Subtype.ext
      show G.turn (iFun (G.turn (iFun q.1.1 q.2) q.1.1) (rFun q.1.1 q.2))
        (G.turn (iFun q.1.1 q.2) q.1.1) = q.1.1
      rw [hi, G.invol]
    · exact hr

/-! ### The six spectra and Baire class one spectra (§1.1–§1.2) -/

/-- Clopen perfect matching spectrum `C(G)`. -/
def clopenPerfect : Set ℕ :=
  {k | ∃ inst : Inst V I k, G.IsPerfect k inst ∧ IsLocallyConstant inst}

/-- Clopen one-sided coverage spectrum `C_s(G)` (`false` = `C₀`, `true` = `C₁`). -/
def clopenSide (s : Bool) : Set ℕ :=
  {k | ∃ inst : Inst V I k, G.CoversSide s k inst ∧ IsLocallyConstant inst}

/-- Baire class one perfect matching spectrum. -/
def bairePerfect : Set ℕ :=
  {k | ∃ inst : Inst V I k, G.IsPerfect k inst ∧ BaireOne inst}

/-- Baire class one one-sided coverage spectrum. -/
def baireSide (s : Bool) : Set ℕ :=
  {k | ∃ inst : Inst V I k, G.CoversSide s k inst ∧ BaireOne inst}

/-- Borel perfect matching spectrum `B(G)`. -/
def borelPerfect [MeasurableSpace V] : Set ℕ :=
  {k | ∃ inst : Inst V I k, G.IsPerfect k inst ∧ IsBorelMap inst}

/-- Borel one-sided coverage spectrum `B_s(G)` (`false` = `B₀`, `true` = `B₁`). -/
def borelSide [MeasurableSpace V] (s : Bool) : Set ℕ :=
  {k | ∃ inst : Inst V I k, G.CoversSide s k inst ∧ IsBorelMap inst}

theorem clopenPerfect_subset_clopenSide (s : Bool) : G.clopenPerfect ⊆ G.clopenSide s := by
  rintro k ⟨inst, hp, hlc⟩
  refine ⟨inst, ?_, hlc⟩
  cases s
  · exact ((G.isPerfect_iff_covers_both k inst).mp hp).1
  · exact ((G.isPerfect_iff_covers_both k inst).mp hp).2

theorem clopenSide_subset_baireSide (s : Bool) : G.clopenSide s ⊆ G.baireSide s := by
  rintro k ⟨inst, hc, hlc⟩
  exact ⟨inst, hc, .of_lc hlc⟩

theorem clopenPerfect_subset_bairePerfect : G.clopenPerfect ⊆ G.bairePerfect := by
  rintro k ⟨inst, hp, hlc⟩
  exact ⟨inst, hp, .of_lc hlc⟩

theorem baireSide_subset_borelSide [MeasurableSpace V] [BorelSpace V] (s : Bool) :
    G.baireSide s ⊆ G.borelSide s := by
  rintro k ⟨inst, hc, hb⟩
  exact ⟨inst, hc, hb.isBorelMap⟩

theorem bairePerfect_subset_borelPerfect [MeasurableSpace V] [BorelSpace V] :
    G.bairePerfect ⊆ G.borelPerfect := by
  rintro k ⟨inst, hp, hb⟩
  exact ⟨inst, hp, hb.isBorelMap⟩

theorem clopenSide_subset_borelSide [MeasurableSpace V] [BorelSpace V] (s : Bool) :
    G.clopenSide s ⊆ G.borelSide s :=
  (G.clopenSide_subset_baireSide s).trans (G.baireSide_subset_borelSide s)

theorem borelPerfect_subset_borelSide [MeasurableSpace V] (s : Bool) :
    G.borelPerfect ⊆ G.borelSide s := by
  rintro k ⟨inst, hp, hb⟩
  refine ⟨inst, ?_, hb⟩
  cases s
  · exact ((G.isPerfect_iff_covers_both k inst).mp hp).1
  · exact ((G.isPerfect_iff_covers_both k inst).mp hp).2

/-! ### Invariant probabilities on clopens (§1.2, §9.2) -/

/-- A finitely additive invariant probability on the clopen subsets of `V` (§1.2). -/
structure InvariantProb (G : ColorGraph V I) where
  val : Set V → ℝ
  nonneg : ∀ U, IsClopen U → 0 ≤ val U
  univ_one : val Set.univ = 1
  add_disjoint : ∀ U W, IsClopen U → IsClopen W → Disjoint U W → val (U ∪ W) = val U + val W
  inv : ∀ i U, IsClopen U → U ⊆ G.active i ∩ G.sideSet false → val (G.turn i '' U) = val U

namespace InvariantProb

variable {G} (ν : G.InvariantProb)

theorem val_empty : ν.val ∅ = 0 := by
  have h := ν.add_disjoint ∅ ∅ isClopen_empty isClopen_empty (Set.disjoint_empty _)
  simp only [Set.union_empty] at h
  linarith

theorem val_mono {U W : Set V} (hU : IsClopen U) (hW : IsClopen W) (hsub : U ⊆ W) :
    ν.val U ≤ ν.val W := by
  have hd : Disjoint U (W \ U) := disjoint_sdiff_self_right
  have hu : U ∪ (W \ U) = W := Set.union_sdiff_cancel hsub
  have h := ν.add_disjoint U (W \ U) hU (hW.diff hU) hd
  rw [hu] at h
  linarith [ν.nonneg (W \ U) (hW.diff hU)]

theorem val_le_one {U : Set V} (hU : IsClopen U) : ν.val U ≤ 1 :=
  (ν.val_mono hU isClopen_univ (Set.subset_univ U)).trans ν.univ_one.le

theorem inv_side_true (i : I) {U : Set V} (hU : IsClopen U)
    (hsub : U ⊆ G.active i ∩ G.sideSet true) : ν.val (G.turn i '' U) = ν.val U := by
  have hcl : IsClopen (G.turn i '' U) :=
    ⟨(G.turn i).isClosedMap _ hU.isClosed, (G.turn i).isOpenMap _ hU.isOpen⟩
  have hsub0 : G.turn i '' U ⊆ G.active i ∩ G.sideSet false := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hsub hx
    refine ⟨G.stays i x hx'.1, ?_⟩
    have hc := G.changes i x hx'.1
    simp [sideSet] at hx' ⊢
    rw [hc, hx'.2]; rfl
  have himg : G.turn i '' (G.turn i '' U) = U := by
    ext x
    simp [Set.mem_image, G.invol]
  have h := ν.inv i (G.turn i '' U) hcl hsub0
  rw [himg] at h
  exact h.symm

theorem inv_active (i : I) {U : Set V} (hU : IsClopen U) (hsub : U ⊆ G.active i) :
    ν.val (G.turn i '' U) = ν.val U := by
  set U0 := U ∩ G.sideSet false
  set U1 := U ∩ G.sideSet true
  have hU0 : IsClopen U0 := hU.inter (G.isClopen_sideSet false)
  have hU1 : IsClopen U1 := hU.inter (G.isClopen_sideSet true)
  have hd : Disjoint U0 U1 := (G.sideSet_disjoint false).mono Set.inter_subset_right Set.inter_subset_right
  have hu : U0 ∪ U1 = U := by
    ext x; simp only [U0, U1, Set.mem_union, Set.mem_inter_iff, sideSet, Set.mem_ofPred_eq]
    cases G.side x <;> simp
  have hd' : Disjoint (G.turn i '' U0) (G.turn i '' U1) :=
    Set.disjoint_image_of_injective (G.turn i).injective hd
  have hU0' : IsClopen (G.turn i '' U0) :=
    ⟨(G.turn i).isClosedMap _ hU0.isClosed, (G.turn i).isOpenMap _ hU0.isOpen⟩
  have hU1' : IsClopen (G.turn i '' U1) :=
    ⟨(G.turn i).isClosedMap _ hU1.isClosed, (G.turn i).isOpenMap _ hU1.isOpen⟩
  calc ν.val (G.turn i '' U)
      = ν.val (G.turn i '' (U0 ∪ U1)) := by rw [hu]
    _ = ν.val (G.turn i '' U0 ∪ G.turn i '' U1) := by rw [Set.image_union]
    _ = ν.val (G.turn i '' U0) + ν.val (G.turn i '' U1) := ν.add_disjoint _ _ hU0' hU1' hd'
    _ = ν.val U0 + ν.val U1 := by
        rw [ν.inv i U0 hU0 (Set.inter_subset_inter_left _ hsub),
            ν.inv_side_true i hU1 (Set.inter_subset_inter_left _ hsub)]
    _ = ν.val (U0 ∪ U1) := (ν.add_disjoint _ _ hU0 hU1 hd).symm
    _ = ν.val U := by rw [hu]

theorem sum_biUnion {α : Type*} (s : Finset α) (f : α → Set V)
    (hcl : ∀ a ∈ s, IsClopen (f a))
    (hdisj : (s : Set α).PairwiseDisjoint f) :
    ν.val (⋃ a ∈ s, f a) = ∑ a ∈ s, ν.val (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [ν.val_empty]
  | @insert a s ha ih =>
    have hfa : IsClopen (f a) := hcl a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, IsClopen (f b) := fun b hb => hcl b (Finset.mem_insert_of_mem hb)
    have hucl : IsClopen (⋃ b ∈ s, f b) := by
      have : (⋃ b ∈ s, f b) = ⋃ b : {x // x ∈ s}, f b.1 := by ext x; simp
      rw [this]
      exact ⟨isClosed_iUnion_of_finite fun b => (hfs b.1 b.2).isClosed,
             isOpen_iUnion fun b => (hfs b.1 b.2).isOpen⟩
    have hd : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ν.add_disjoint _ _ hfa hucl hd,
        ih hfs (hdisj.subset (Finset.subset_insert a s))]

end InvariantProb

def HasInvariantProb (G : ColorGraph V I) : Prop := Nonempty G.InvariantProb

def HasFullSupportInvariantProb (G : ColorGraph V I) : Prop :=
  ∃ ν : G.InvariantProb, ∀ U, IsClopen U → U.Nonempty → 0 < ν.val U

end ColorGraph

/-! ### Numerical semigroups and the admissibility conditions of Theorem 1 (§1.2) -/

/-- A subset of `ℕ` is an additive submonoid with finite complement (a numerical semigroup). -/
def IsNumericalSemigroup (D : AddSubmonoid ℕ) : Prop := (D : Set ℕ)ᶜ.Finite

/-- Admissibility conditions (1)–(3) in Theorem 1 for degree `d ≥ 3` (§1.2). -/
structure AdmissibleFive (d : ℕ) (M U0 U1 T0 T1 : AddSubmonoid ℕ) : Prop where
  u0_cofin : IsNumericalSemigroup U0
  u1_cofin : IsNumericalSemigroup U1
  t0_cofin : IsNumericalSemigroup T0
  t1_cofin : IsNumericalSemigroup T1
  d_mem : d ∈ M
  m_le_u0 : M ≤ U0
  m_le_u1 : M ≤ U1
  u0_le_t0 : U0 ≤ T0
  u1_le_t1 : U1 ≤ T1
  comp_u0 : ∀ k ∈ U0, (d - 1) * k ∈ U1
  comp_u1 : ∀ k ∈ U1, (d - 1) * k ∈ U0
  comp_t0 : ∀ k ∈ T0, (d - 1) * k ∈ T1
  comp_t1 : ∀ k ∈ T1, (d - 1) * k ∈ T0

/-- Admissibility conditions of Theorem 8 (invariant probability allowed, no cofiniteness). -/
structure AdmissibleFiveWeak (d : ℕ) (M U0 U1 T0 T1 : AddSubmonoid ℕ) : Prop where
  d_mem : d ∈ M
  m_le_u0 : M ≤ U0
  m_le_u1 : M ≤ U1
  u0_le_t0 : U0 ≤ T0
  u1_le_t1 : U1 ≤ T1
  comp_u0 : ∀ k ∈ U0, (d - 1) * k ∈ U1
  comp_u1 : ∀ k ∈ U1, (d - 1) * k ∈ U0
  comp_t0 : ∀ k ∈ T0, (d - 1) * k ∈ T1
  comp_t1 : ∀ k ∈ T1, (d - 1) * k ∈ T0

end Paper3
