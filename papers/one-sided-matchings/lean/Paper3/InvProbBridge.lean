import Paper3.InvProbUnion

/-!
# Paper 3, §9: `BalancedStars → InvariantProb` bridge and level-free star/load helpers
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace InvariantProb

open TreeSpec BlockTreeSpec PartialForests TreeMarkov Charges TableAlgebra Theorem1

/-! ### 2. `BalancedStars → InvariantProb` -/

section TreeMarkovToProb

/-- Convert a `TreeMarkov.BalancedStars spec` with total weight `1` into an `InvariantProb` on
`spec.toColorGraph`. -/
def balancedStarsToInvariantProb {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)
    (htot : (∑ s ∈ B.stars, B.wStar s) = 1) : spec.toColorGraph.InvariantProb where
  val U := if h : IsClopen U then ((B.mkTreeMarkovCharge.val ⟨U, h⟩ : ℚ) : ℝ) else 0
  nonneg U hU := by
    simp only [hU, ↓reduceDIte]
    exact_mod_cast B.mkTreeMarkovCharge_nonneg ⟨U, hU⟩
  univ_one := by
    simp only [isClopen_univ, ↓reduceDIte]
    have h1 := B.mkTreeMarkovCharge_rootStar (fun _ => True) isClopen_univ
    simp only [Finset.filter_true] at h1
    have hEq : ({x : FullTree spec | True} : Set (FullTree spec)) = Set.univ := Set.ofPred_true
    have h2 : B.mkTreeMarkovCharge.val ⟨Set.univ, isClopen_univ⟩ = 1 := by
      rw [← htot, ← h1]
      exact B.mkTreeMarkovCharge.val_congr hEq.symm
    exact_mod_cast h2
  add_disjoint U W hU hW hdj := by
    simp only [hU.union hW, hU, hW, ↓reduceDIte]
    have h1 := B.mkTreeMarkovCharge.add_disjoint ⟨U, hU⟩ ⟨W, hW⟩ hdj
    exact_mod_cast h1
  inv c U hU _ := by
    have hcl : IsClopen (spec.toColorGraph.turn c '' U) :=
      ⟨(spec.toColorGraph.turn c).isClosedMap _ hU.isClosed, (spec.toColorGraph.turn c).isOpenMap _ hU.isOpen⟩
    simp only [hcl, hU, ↓reduceDIte]
    exact_mod_cast B.mkTreeMarkovCharge_invariant c ⟨U, hU⟩

theorem balancedStarsToInvariantProb_pos {d : ℕ} {spec : TreeSpec d} (B : BalancedStars spec)
    (htot : (∑ s ∈ B.stars, B.wStar s) = 1) {U : Set (FullTree spec)} (hU : IsClopen U)
    {x : FullTree spec} (hxU : x ∈ U) (hxS : x ∈ B.Supp) :
    0 < (balancedStarsToInvariantProb B htot).val U := by
  simp only [balancedStarsToInvariantProb, hU, ↓reduceDIte]
  exact_mod_cast B.mkTreeMarkovCharge_pos_of_mem_supp hU hxU hxS

end TreeMarkovToProb

/-! ### 3. Generic flat (level-free) `VisBox` star constructors and `KMark` phase load -/

section FlatHelpers

/-- Generic `(v, w - v, 0, ..., 0)` full tuple in `VisBox w` of length `d ≥ 3`. -/
def pairFullVecBox {β : Type} {d : ℕ} (_hd : 3 ≤ d) {w : β → ℕ} (v : VisBox w) : Fin d → VisBox w :=
  fun r => if r.1 = 0 then v else if r.1 = 1 then visBoxSub v else visBoxZero w

theorem sum_pairFullVecBox {β : Type} {d : ℕ} (hd : 3 ≤ d) {w : β → ℕ} (v : VisBox w) :
    (∑ r : Fin d, visBoxVal (pairFullVecBox hd v r)) = w := by
  let r0 : Fin d := ⟨0, by omega⟩
  let r1 : Fin d := ⟨1, by omega⟩
  have h01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1} : Finset (Fin d)))]
  · rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    simp [pairFullVecBox, r0, r1, visBoxVal_add_sub]
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h0 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
    have h1 : r.1 ≠ 1 := fun h => hr.2 (Fin.ext h)
    simp [pairFullVecBox, h0, h1]

/-- Build a level-free bipartite star on `Bool` with colors `C : Fin d → Fin (d + 1)` and
edge labels `V : Fin d → α`. -/
def mkFlatStar {d : ℕ} {α : Type} (s : Bool) (C : Fin d → Fin (d + 1)) (V : Fin d → α) :
    Bool × (Fin (d + 1) → Unit ⊕ (Bool × α)) :=
  (s, fun c => if h : ∃ r : Fin d, C r = c then Sum.inr (!s, V (Classical.choose h)) else Sum.inl ())

theorem mkFlatStar_apply {d : ℕ} {α : Type} (s : Bool) {C : Fin d → Fin (d + 1)}
    (hC : Function.Injective C) (V : Fin d → α) (r : Fin d) :
    (mkFlatStar s C V).2 (C r) = Sum.inr (!s, V r) := by
  have hex : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
  have hch : Classical.choose hex = r := hC (Classical.choose_spec hex)
  simp only [mkFlatStar, dite_eq_left hex, hch]

theorem mkFlatStar_apply_not_mem {d : ℕ} {α : Type} (s : Bool) (C : Fin d → Fin (d + 1))
    (V : Fin d → α) {c : Fin (d + 1)} (hc : ∀ r, C r ≠ c) :
    (mkFlatStar s C V).2 c = Sum.inl () := by
  have hno : ¬ ∃ r : Fin d, C r = c := fun ⟨r, hr⟩ => hc r hr
  simp only [mkFlatStar, dite_eq_right hno]

theorem mkFlatStar_active_card {d : ℕ} {α : Type} (s : Bool) {C : Fin d → Fin (d + 1)}
    (hC : Function.Injective C) (V : Fin d → α) :
    (Finset.univ.filter fun c : Fin (d + 1) => ((mkFlatStar s C V).2 c).isRight).card = d := by
  have hEq : (Finset.univ.filter fun c : Fin (d + 1) => ((mkFlatStar s C V).2 c).isRight) =
      Finset.univ.image C := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    dsimp only [mkFlatStar]
    by_cases h : ∃ r : Fin d, C r = c
    · simp only [h, ↓reduceDIte, Sum.isRight_inr]
    · simp only [h, ↓reduceDIte, Sum.isRight_inl, Bool.false_eq_true]
  rw [hEq, Finset.card_image_of_injective _ hC, Finset.card_univ, Fintype.card_fin]

/-- Flip the central side and all neighbor sides of a `Bool`-typed star, keeping edge marks fixed. -/
def flipBoolStar {Col E : Type} (st : Bool × (Col → Unit ⊕ (Bool × E))) :
    Bool × (Col → Unit ⊕ (Bool × E)) :=
  (!st.1, fun c => match st.2 c with
    | Sum.inl () => Sum.inl ()
    | Sum.inr (t', e) => Sum.inr (!t', e))

theorem flipBoolStar_invol {Col E : Type} (st : Bool × (Col → Unit ⊕ (Bool × E))) :
    flipBoolStar (flipBoolStar st) = st := by
  refine Prod.ext (Bool.not_not st.1) (funext fun c => ?_)
  dsimp only [flipBoolStar]
  cases st.2 c with
  | inl u => cases u; rfl
  | inr p => simp

theorem flipBoolStar_mkFlatStar {d : ℕ} {α : Type} (s : Bool) (C : Fin d → Fin (d + 1)) (V : Fin d → α) :
    flipBoolStar (mkFlatStar s C V) = mkFlatStar (!s) C V := by
  refine Prod.ext rfl (funext fun c => ?_)
  dsimp only [flipBoolStar, mkFlatStar]
  split_ifs <;> simp

/-- Generic Borel `k`-copy perfect load on `FullTree spec.kTreeSpec` for ANY `BlockTreeSpec d`
all of whose visible stars have exact degree `d`, putting `k` on the unique `phase = 0` edge! -/
def flatPhaseLoadU {d : ℕ} [NeZero d] (spec : BlockTreeSpec d) (k : ℕ)
    (x : FullTree spec.kTreeSpec) (c : spec.Col) : ℕ :=
  if (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0 then k else 0

theorem flatPhaseLoadU_valid {d : ℕ} [NeZero d] (spec : BlockTreeSpec d) (k : ℕ) :
    spec.kTreeSpec.toColorGraph.ValidLoad (flatPhaseLoadU spec k) := by
  refine ⟨fun x c hnot => by
      have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot
      simp [flatPhaseLoadU, hnot'],
    fun x c hact => ?_⟩
  have hact' : (x.1.1 (RWord.single c)).1 = true := hact
  have hact'' : ((spec.kTreeSpec.fullTurn c x).1.1 (RWord.single c)).1 = true :=
    spec.kTreeSpec.toColorGraph.stays c x hact
  have hmark : ((spec.kTreeSpec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
    rw [spec.kTreeSpec.fullTurn_val_of_active c hact']
    simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
      show RWord.single c ≠ RWord.nil from fun h => by
        have := congrArg (fun u : RWord spec.Col => u.1.length) h; simp [RWord.single, RWord.nil] at this]
  change flatPhaseLoadU spec k (spec.kTreeSpec.fullTurn c x) c = flatPhaseLoadU spec k x c
  simp only [flatPhaseLoadU, hact', hact'', hmark]

theorem flatPhaseLoadU_borel {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    [MeasurableSpace (FullTree spec.kTreeSpec)] [BorelSpace (FullTree spec.kTreeSpec)] (k : ℕ) :
    IsBorelMap (flatPhaseLoadU spec k) := by
  apply isBorelMap_pi
  intro c
  let : MeasurableSpace (KMark d) := borel (KMark d)
  have : BorelSpace (KMark d) := ⟨rfl⟩
  have hcont_act : Continuous (fun x : FullTree spec.kTreeSpec => (x.1.1 (RWord.single c)).1) :=
    continuous_fst.comp ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal))
  have hcont_km : Continuous (fun x : FullTree spec.kTreeSpec => (x.1.1 (RWord.single c)).2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)))))
  have hSet : MeasurableSet {x : FullTree spec.kTreeSpec |
      (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} :=
    ((isClosed_singleton.preimage hcont_act).measurableSet).inter
      (hcont_km.measurable (KMark.isBorelMap_phase 0))
  intro n
  have hEq : (fun x => flatPhaseLoadU spec k x c) ⁻¹' {n} =
      (if n = k then {x | (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} else ∅) ∪
      (if n = 0 then {x | (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ else ∅) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, flatPhaseLoadU]
    by_cases h : (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0
    · rw [ite_eq_left h]
      by_cases hnk : n = k
      · subst hnk; simp [h]
      · by_cases hn0 : n = 0
        · subst hn0; simp [hnk, Ne.symm hnk, h]
        · simp [hnk, hn0, Ne.symm hnk]
    · rw [ite_eq_right h]
      by_cases hn0 : n = 0
      · subst hn0; simp [h]
      · by_cases hnk : n = k
        · subst hnk; simp [hn0, Ne.symm hn0, h]
        · simp [hn0, hnk, Ne.symm hn0]
  rw [hEq]
  refine MeasurableSet.union ?_ ?_
  · split_ifs; exact hSet; exact MeasurableSet.empty
  · split_ifs; exact hSet.compl; exact MeasurableSet.empty

theorem sum_flatPhaseLoadU {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    (hdeg : ∀ st ∈ spec.visStar, (Finset.univ.filter fun c => (st.2 c).isRight).card = d)
    (k : ℕ) (x : FullTree spec.kTreeSpec) :
    (∑ c : spec.Col, flatPhaseLoadU spec k x c) = k := by
  have hst := x.2.1.2.2.2.2 RWord.nil x.2.1.1
  rcases hst with ⟨hvis, v, pos, hpos_inj, hpos_km⟩
  let Act : Finset spec.Col := Finset.univ.filter fun c => (x.1.1 (RWord.single c)).1 = true
  have hAct_eq : Act = Finset.univ.filter fun c => ((spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil)).2 c).isRight := by
    ext c
    simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [projStar, bareStarAt]
    rw [RWord.neighbor_nil]
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · simp [h]
    · simp [h]
  have hcard : Act.card = d := hAct_eq ▸ hdeg _ hvis
  have hbij_pos : Set.BijOn pos (Act : Set spec.Col) (Set.univ : Set (Fin d)) := by
    have hinj : Set.InjOn pos (Act : Set spec.Col) := fun c₁ h1 c₂ h2 heq => by
      by_contra hne
      have hr1 : ((spec.kTreeSpec.bareStarAt x.1.1 RWord.nil).2 c₁).isRight = true := by
        have h1' := (Finset.mem_filter.mp h1).2; simp [bareStarAt, RWord.neighbor_nil, h1']
      have hr2 : ((spec.kTreeSpec.bareStarAt x.1.1 RWord.nil).2 c₂).isRight = true := by
        have h2' := (Finset.mem_filter.mp h2).2; simp [bareStarAt, RWord.neighbor_nil, h2']
      exact hpos_inj c₁ c₂ hr1 hr2 hne heq
    have hcard_img : (Act.image pos).card = Fintype.card (Fin d) := by
      rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
    have himg_univ : Act.image pos = Finset.univ := Finset.eq_univ_of_card _ hcard_img
    exact ⟨fun _ _ => Set.mem_univ _, hinj, fun r _ => by
      have hr : r ∈ Act.image pos := himg_univ.symm ▸ Finset.mem_univ r
      rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
      exact ⟨c, hc, rfl⟩⟩
  obtain ⟨r0, hr0_ph, hr0_uniq⟩ := KMark.existsUnique_phase_zero v
  obtain ⟨c0, hc0A, hpos_c0⟩ := hbij_pos.surjOn (Set.mem_univ r0)
  have hkm_eq : ∀ c ∈ Act, (x.1.1 (RWord.single c)).2.2.1.2 = (KMark.shift (d := d))^[pos c] v := fun c hc => by
    have hc' : (x.1.1 (RWord.single c)).1 = true := (Finset.mem_filter.mp hc).2
    have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    have hm : (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil).2 c =
        Sum.inr ((x.1.1 (RWord.single c)).2.1, (x.1.1 (RWord.single c)).2.2.1) := by
      simp [bareStarAt, RWord.neighbor_nil, hew, hc']
    exact hpos_km c _ _ _ hm
  rw [Finset.sum_eq_single c0]
  · have hc0' : (x.1.1 (RWord.single c0)).1 = true := (Finset.mem_filter.mp hc0A).2
    simp only [flatPhaseLoadU, hc0', hkm_eq c0 hc0A, hpos_c0, hr0_ph, and_self, ↓reduceIte]
  · intro c _ hcne
    by_cases hcA : c ∈ Act
    · have hne_ph : KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 ≠ 0 := fun hph => by
        rw [hkm_eq c hcA] at hph
        exact hcne (hbij_pos.injOn hcA hc0A ((hr0_uniq (pos c) hph).trans hpos_c0.symm))
      simp [flatPhaseLoadU, hne_ph]
    · have hf : ¬ (x.1.1 (RWord.single c)).1 = true := fun ht => hcA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      simp [flatPhaseLoadU, hf]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem flat_kTreeSpec_borelPerfect {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)
    [MeasurableSpace (FullTree spec.kTreeSpec)] [BorelSpace (FullTree spec.kTreeSpec)]
    (hdeg : ∀ st ∈ spec.visStar, (Finset.univ.filter fun c => (st.2 c).isRight).card = d)
    (k : ℕ) : k ∈ spec.kTreeSpec.toColorGraph.borelPerfect := by
  rw [spec.kTreeSpec.toColorGraph.mem_borelPerfect_iff_load]
  exact ⟨flatPhaseLoadU spec k, ⟨flatPhaseLoadU_valid spec k, sum_flatPhaseLoadU spec hdeg k⟩,
    flatPhaseLoadU_borel spec k⟩

/-- Generic `VisBox` coordinate load on `spec.visTreeSpec` (for `Vis = VisBox w`). -/
def flatCoordLoadT {d : ℕ} [NeZero d] {β : Type} {w : β → ℕ}
    (spec : BlockTreeSpec d) (hVis : spec.Vis = VisBox w) (b : β)
    (x : FullTree spec.visTreeSpec) (c : spec.Col) : ℕ :=
  if (x.1.1 (RWord.single c)).1 = true then visBoxVal (cast hVis (x.1.1 (RWord.single c)).2.2.1) b else 0

/-- Generic `VisBox` coordinate load on `spec.kTreeSpec` (for `Vis = VisBox w`). -/
def flatCoordLoadU {d : ℕ} [NeZero d] {β : Type} {w : β → ℕ}
    (spec : BlockTreeSpec d) (hVis : spec.Vis = VisBox w) (b : β)
    (x : FullTree spec.kTreeSpec) (c : spec.Col) : ℕ :=
  if (x.1.1 (RWord.single c)).1 = true then visBoxVal (cast hVis (x.1.1 (RWord.single c)).2.2.1.1) b else 0

theorem flatCoordLoadT_valid {d : ℕ} [NeZero d] {β : Type} {w : β → ℕ}
    (spec : BlockTreeSpec d) (hVis : spec.Vis = VisBox w) (b : β) :
    spec.visTreeSpec.toColorGraph.ValidLoad (flatCoordLoadT spec hVis b) := by
  refine ⟨fun x c hnot => by have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot; simp [flatCoordLoadT, hnot'],
    fun x c hact => ?_⟩
  have hact' : (x.1.1 (RWord.single c)).1 = true := hact
  have hact'' : ((spec.visTreeSpec.fullTurn c x).1.1 (RWord.single c)).1 = true :=
    spec.visTreeSpec.toColorGraph.stays c x hact
  have hmark : ((spec.visTreeSpec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
    rw [spec.visTreeSpec.fullTurn_val_of_active c hact']
    simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
      show RWord.single c ≠ RWord.nil from fun h => by
        have := congrArg (fun u : RWord spec.Col => u.1.length) h; simp [RWord.single, RWord.nil] at this]
  change flatCoordLoadT spec hVis b (spec.visTreeSpec.fullTurn c x) c = flatCoordLoadT spec hVis b x c
  simp only [flatCoordLoadT, hact', hact'', hmark]

theorem flatCoordLoadT_lc {d : ℕ} [NeZero d] {β : Type} {w : β → ℕ}
    (spec : BlockTreeSpec d) (hVis : spec.Vis = VisBox w) (b : β) :
    IsLocallyConstant (flatCoordLoadT spec hVis b) := by
  apply locallyConstant_pi; intro c
  have hc : Continuous (fun x : FullTree spec.visTreeSpec => x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)
  have h1 : Continuous (fun x : FullTree spec.visTreeSpec =>
      ((x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.2.1)) :=
    (continuous_fst.comp hc).prodMk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc)))
  exact ((IsLocallyConstant.iff_continuous _).mpr h1).comp fun p =>
    if p.1 = true then visBoxVal (cast hVis p.2) b else 0

theorem flatCoordLoadU_valid {d : ℕ} [NeZero d] {β : Type} {w : β → ℕ}
    (spec : BlockTreeSpec d) (hVis : spec.Vis = VisBox w) (b : β) :
    spec.kTreeSpec.toColorGraph.ValidLoad (flatCoordLoadU spec hVis b) := by
  refine ⟨fun x c hnot => by have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot; simp [flatCoordLoadU, hnot'],
    fun x c hact => ?_⟩
  have hact' : (x.1.1 (RWord.single c)).1 = true := hact
  have hact'' : ((spec.kTreeSpec.fullTurn c x).1.1 (RWord.single c)).1 = true :=
    spec.kTreeSpec.toColorGraph.stays c x hact
  have hmark : ((spec.kTreeSpec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
    rw [spec.kTreeSpec.fullTurn_val_of_active c hact']
    simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
      show RWord.single c ≠ RWord.nil from fun h => by
        have := congrArg (fun u : RWord spec.Col => u.1.length) h; simp [RWord.single, RWord.nil] at this]
  change flatCoordLoadU spec hVis b (spec.kTreeSpec.fullTurn c x) c = flatCoordLoadU spec hVis b x c
  simp only [flatCoordLoadU, hact', hact'', hmark]

theorem flatCoordLoadU_lc {d : ℕ} [NeZero d] {β : Type} {w : β → ℕ}
    (spec : BlockTreeSpec d) (hVis : spec.Vis = VisBox w) (b : β) :
    IsLocallyConstant (flatCoordLoadU spec hVis b) := by
  apply locallyConstant_pi; intro c
  have hc : Continuous (fun x : FullTree spec.kTreeSpec => x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)
  have h1 : Continuous (fun x : FullTree spec.kTreeSpec =>
      ((x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.2.1.1)) :=
    (continuous_fst.comp hc).prodMk
      (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc))))
  exact ((IsLocallyConstant.iff_continuous _).mpr h1).comp fun p =>
    if p.1 = true then visBoxVal (cast hVis p.2) b else 0

end FlatHelpers


end InvariantProb
end Paper3
