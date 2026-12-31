import Paper3.FullTree

/-!
# Paper 3, §3.2 & §6.4: Rerooting `ColorGraph`, forest/regularity properties, and `forceBit`

Equips `FullTree spec` with its rerooting `ColorGraph` (`toColorGraph`), proves acyclicity
(`isForest_toColorGraph`) and `d`-regularity (`regular_toColorGraph`), and defines the continuous
commuting bit-forcing map `forceBit` used in §6.4.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

/-! ### Rerooting, `ColorGraph`, forest property, and bit-forcing on `FullTree spec` (§3.2) -/

/-- Reroot a raw full tree across color `c`. -/
def fullRerootRaw (c : spec.Col) (x : FullRaw spec) : FullRaw spec :=
  (spec.bareRerootRaw c x.1, fun w => x.2.1 (w.step c), fun w => x.2.2 (w.step c))

theorem fullRerootRaw_invol (c : spec.Col) {x : FullRaw spec} (hx : (x.1 RWord.nil).2.2.1 = default) :
    spec.fullRerootRaw c (spec.fullRerootRaw c x) = x := by
  refine Prod.ext (spec.bareRerootRaw_invol c hx) (Prod.ext ?_ ?_)
  · funext w; simp [fullRerootRaw]
  · funext w; simp [fullRerootRaw]

theorem continuous_fullRerootRaw (c : spec.Col) : Continuous (spec.fullRerootRaw c) :=
  ((spec.continuous_bareRerootRaw c).comp continuous_fst).prodMk
    ((continuous_pi fun w => (continuous_apply (w.step c)).comp (continuous_fst.comp continuous_snd)).prodMk
     (continuous_pi fun w => (continuous_apply (w.step c)).comp (continuous_snd.comp continuous_snd)))

theorem isFullValid_reroot (c : spec.Col) {x : FullRaw spec} (hx : spec.IsFullValid x)
    (hact : (x.1 (RWord.single c)).1 = true) : spec.IsFullValid (spec.fullRerootRaw c x) := by
  refine ⟨spec.isBareValid_reroot c hx.1 hact, fun w => hx.2.1 (w.step c),
    fun w hw => hx.2.2.1 (w.step c) hw, fun u v j hu hv hpos hle => ?_⟩
  exact hx.2.2.2 (u.step c) (v.step c) j hu hv (by rwa [RWord.dist_step]) (by rwa [RWord.dist_step])

/-- Rerooting across color `c` as an involutive homeomorphism of `FullTree spec`. -/
def fullTurn (c : spec.Col) : FullTree spec ≃ₜ FullTree spec := by
  let f (x : FullTree spec) : FullTree spec :=
    if h : (x.1.1 (RWord.single c)).1 = true then
      ⟨spec.fullRerootRaw c x.1, spec.isFullValid_reroot c x.2 h⟩
    else x
  have hinvol : ∀ x, f (f x) = x := fun x => by
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · have h' : ((spec.fullRerootRaw c x.1).1 (RWord.single c)).1 = true := by
        simp [fullRerootRaw, bareRerootRaw, x.2.1.1]
      apply Subtype.ext
      simp only [f, dite_eq_left h, dite_eq_left h']
      exact spec.fullRerootRaw_invol c x.2.1.2.1
    · simp [f, h]
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    let U : Set (FullTree spec) := {x | (x.1.1 (RWord.single c)).1 = true}
    have hU : IsClopen U := by
      have hc : Continuous (fun x : FullTree spec => (x.1.1 (RWord.single c)).1) :=
        continuous_fst.comp ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal))
      exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x.1.1 (RWord.single c)).1 = true
    · have hEq : (fun y : FullTree spec => (f y).1) =ᶠ[nhds x] fun y : FullTree spec => spec.fullRerootRaw c y.1 := by
        filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        change (y.1.1 (RWord.single c)).1 = true at hy
        simp [f, hy]
      exact ((spec.continuous_fullRerootRaw c).comp continuous_subtypeVal).continuousAt.congr hEq.symm
    · have hEq : (fun y : FullTree spec => (f y).1) =ᶠ[nhds x] Subtype.val := by
        filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [f, show (y.1.1 (RWord.single c)).1 ≠ true from hy]
      exact continuous_subtypeVal.continuousAt.congr hEq.symm
  exact ⟨⟨f, f, hinvol, hinvol⟩, hcont, hcont⟩

theorem fullTurn_val_of_active (c : spec.Col) {x : FullTree spec}
    (hx : (x.1.1 (RWord.single c)).1 = true) :
    (spec.fullTurn c x).1 = spec.fullRerootRaw c x.1 := by
  change (if h : (x.1.1 (RWord.single c)).1 = true then
      (⟨spec.fullRerootRaw c x.1, spec.isFullValid_reroot c x.2 h⟩ : FullTree spec)
    else x).1 = _
  simp [hx]

theorem fullTurn_of_not_active (c : spec.Col) {x : FullTree spec}
    (hx : (x.1.1 (RWord.single c)).1 ≠ true) :
    spec.fullTurn c x = x := by
  apply Subtype.ext
  change (if h : (x.1.1 (RWord.single c)).1 = true then
      (⟨spec.fullRerootRaw c x.1, spec.isFullValid_reroot c x.2 h⟩ : FullTree spec)
    else x).1 = x.1
  simp [hx]

/-- The `ColorGraph` on `FullTree spec` formed by rerooting along colors (§3.2). -/
def toColorGraph : ColorGraph (FullTree spec) spec.Col where
  side := fun x => spec.side (x.1.1 RWord.nil).2.1
  side_lc := by
    have hc : Continuous (fun x : FullTree spec => spec.side (x.1.1 RWord.nil).2.1) :=
      continuous_of_discreteTopology.comp
        ((continuous_fst.comp continuous_snd).comp
          ((continuous_apply RWord.nil).comp (continuous_fst.comp continuous_subtypeVal)))
    exact (IsLocallyConstant.iff_continuous _).mpr hc
  active := fun c => {x | (x.1.1 (RWord.single c)).1 = true}
  active_clopen := fun c => by
    have hc : Continuous (fun x : FullTree spec => (x.1.1 (RWord.single c)).1) :=
      continuous_fst.comp ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal))
    exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
  turn := spec.fullTurn
  invol := fun c x => (spec.fullTurn c).left_inv x
  stays := fun c x hx => by
    change ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true
    rw [spec.fullTurn_val_of_active c hx]
    simp [fullRerootRaw, bareRerootRaw, x.2.1.1]
  changes := fun c x hx => by
    have hx' : (x.1.1 (RWord.single c)).1 = true := hx
    have hstar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
    have hmem : (spec.bareStarAt x.1.1 RWord.nil).2 c =
        Sum.inr ((x.1.1 (RWord.single c)).2.1, (x.1.1 (RWord.single c)).2.2.1) := by
      simp only [bareStarAt, RWord.neighbor_nil, hx', ↓reduceIte]
      have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
        unfold RWord.edgeWord
        rw [RWord.neighbor_nil]
        simp [RWord.nil, RWord.single]
      rw [hew]
    have hbip := spec.star_bipartite _ hstar c _ _ hmem
    change spec.side ((spec.fullTurn c x).1.1 RWord.nil).2.1 = !spec.side (x.1.1 RWord.nil).2.1
    rw [spec.fullTurn_val_of_active c hx']
    simpa [bareStarAt, fullRerootRaw, bareRerootRaw] using hbip
  unique := fun x c₁ c₂ h1 h2 heq => by
    by_contra hne
    have h1' : (x.1.1 (RWord.single c₁)).1 = true := h1
    have h2' : (x.1.1 (RWord.single c₂)).1 = true := h2
    have hdm : ((spec.fullTurn c₁ x).1.2.2 RWord.nil 1) = ((spec.fullTurn c₂ x).1.2.2 RWord.nil 1) :=
      congrArg (fun z : FullTree spec => z.1.2.2 RWord.nil 1) heq
    rw [spec.fullTurn_val_of_active c₁ h1', spec.fullTurn_val_of_active c₂ h2'] at hdm
    simp only [fullRerootRaw, RWord.step_nil] at hdm
    have hdist : RWord.dist (RWord.single c₁) (RWord.single c₂) = 2 := by
      simp [RWord.dist, RWord.single, RWord.lcp, hne]
    exact x.2.2.2.2 (RWord.single c₁) (RWord.single c₂) 1 h1' h2' (by omega) (by omega) hdm

/-- Iterated rerooting along a list of colors (walking from the root along `l`). -/
def walkEnd (spec : TreeSpec d) : List spec.Col → FullTree spec → FullTree spec
  | [], x => x
  | c :: rest, x => walkEnd spec rest (spec.fullTurn c x)

/-- Walking along a reduced word `w` of active steps lands at a tree whose root data equals
`x`'s data at `w`! -/
theorem walkEnd_coords (x : FullTree spec) (l : List spec.Col) (hl : l.IsChain (· ≠ ·))
    (hact : ∀ (k : ℕ) (hk : k < l.length),
      walkEnd spec (l.take k) x ∈ spec.toColorGraph.active l[k]) :
    (x.1.1 ⟨l, hl⟩).1 = true ∧
    ∀ u : RWord spec.Col,
      ((walkEnd spec l x).1.1 u).1 = (x.1.1 (l.foldr RWord.step u)).1 ∧
      (walkEnd spec l x).1.2.2 u = x.1.2.2 (l.foldr RWord.step u) := by
  induction l generalizing x with
  | nil =>
    exact ⟨x.2.1.1, fun u => ⟨rfl, rfl⟩⟩
  | cons c rest ih =>
    have hc : x ∈ spec.toColorGraph.active c := by
      have hc0 := hact 0 (by simp)
      simp only [List.take_zero, walkEnd, List.getElem_cons_zero] at hc0
      exact hc0
    have hc' : (x.1.1 (RWord.single c)).1 = true := hc
    have hrest_chain : rest.IsChain (· ≠ ·) := hl.tail
    have hrest_act : ∀ (k : ℕ) (hk : k < rest.length),
        walkEnd spec (rest.take k) (spec.fullTurn c x) ∈ spec.toColorGraph.active rest[k] := by
      intro k hk
      have := hact (k + 1) (by simp; omega)
      simpa [walkEnd] using this
    obtain ⟨hpres_rest, hcoords_rest⟩ := ih (spec.fullTurn c x) hrest_chain hrest_act
    have hturn_eq : ∀ u : RWord spec.Col,
        ((spec.fullTurn c x).1.1 u).1 = (x.1.1 (u.step c)).1 ∧
        (spec.fullTurn c x).1.2.2 u = x.1.2.2 (u.step c) := fun u => by
      rw [spec.fullTurn_val_of_active c hc']
      simp [fullRerootRaw, bareRerootRaw]
    have hstep_cons : RWord.step c ⟨rest, hrest_chain⟩ = ⟨c :: rest, hl⟩ := by
      ext
      cases rest with
      | nil => simp [RWord.step, RWord.stepList]
      | cons b bs =>
        have hne : c ≠ b := (List.isChain_cons_cons.mp hl).1
        simp [RWord.step, RWord.stepList, hne]
    refine ⟨?_, fun u => ?_⟩
    · rw [← hstep_cons, ← (hturn_eq ⟨rest, hrest_chain⟩).1]
      exact hpres_rest
    · simp only [walkEnd, List.foldr_cons]
      have h1 := hcoords_rest u
      have h2 := hturn_eq (List.foldr RWord.step u rest)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem foldr_step_nil (l : List spec.Col) (hl : l.IsChain (· ≠ ·)) :
    l.foldr RWord.step RWord.nil = ⟨l, hl⟩ := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    have hrest : rest.IsChain (· ≠ ·) := hl.tail
    simp only [List.foldr_cons, ih hrest]
    ext
    cases rest with
    | nil => simp [RWord.step, RWord.stepList]
    | cons b bs =>
      have hne : c ≠ b := (List.isChain_cons_cons.mp hl).1
      simp [RWord.step, RWord.stepList, hne]

/-- Canonical unique color of an edge in `spec.toColorGraph`. -/
def edgeColor {x y : FullTree spec} (h : spec.toColorGraph.toSimpleGraph.Adj x y) : spec.Col :=
  Classical.choose h

theorem edgeColor_spec {x y : FullTree spec} (h : spec.toColorGraph.toSimpleGraph.Adj x y) :
    x ∈ spec.toColorGraph.active (spec.edgeColor h) ∧ spec.fullTurn (spec.edgeColor h) x = y :=
  Classical.choose_spec h

/-- Extract the sequence of edge colors along a walk in `spec.toColorGraph`. -/
def walkColors (spec : TreeSpec d) :
    ∀ {a b : FullTree spec}, spec.toColorGraph.toSimpleGraph.Walk a b → List spec.Col
  | _, _, .nil => []
  | _, _, .cons h q => spec.edgeColor h :: walkColors spec q

theorem walkColors_length (spec : TreeSpec d) :
    ∀ {a b : FullTree spec} (q : spec.toColorGraph.toSimpleGraph.Walk a b),
    (walkColors spec q).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [walkColors, walkColors_length spec q]

theorem walkEnd_walkColors (spec : TreeSpec d) :
    ∀ {a b : FullTree spec} (q : spec.toColorGraph.toSimpleGraph.Walk a b),
    walkEnd spec (walkColors spec q) a = b
  | _, _, .nil => rfl
  | _, _, .cons h q => by
    simp only [walkColors, walkEnd, (spec.edgeColor_spec h).2]
    exact walkEnd_walkColors spec q

theorem walkColors_active (spec : TreeSpec d) :
    ∀ {a b : FullTree spec} (q : spec.toColorGraph.toSimpleGraph.Walk a b)
    (k : ℕ) (hk : k < (walkColors spec q).length),
    walkEnd spec ((walkColors spec q).take k) a ∈ spec.toColorGraph.active (walkColors spec q)[k]
  | _, _, .nil, _, hk => (Nat.not_lt_zero _ hk).elim
  | a, _, .cons h q, 0, _ => by simpa [walkColors, walkEnd] using (spec.edgeColor_spec h).1
  | a, _, .cons h q, k + 1, hk => by
    have hk' : k < (walkColors spec q).length := by simp [walkColors] at hk; omega
    simpa [walkColors, walkEnd, (spec.edgeColor_spec h).2] using walkColors_active spec q k hk'

theorem walkColors_isChain (spec : TreeSpec d) :
    ∀ {a b : FullTree spec} (q : spec.toColorGraph.toSimpleGraph.Walk a b),
    q.edges.Nodup → (walkColors spec q).IsChain (· ≠ ·)
  | _, _, .nil, _ => by simp [walkColors]
  | _, _, .cons _ .nil, _ => by simp [walkColors]
  | u, _, .cons h₁ (.cons h₂ q), hnodup => by
    simp only [walkColors, List.isChain_cons_cons]
    refine ⟨?_, walkColors_isChain spec (.cons h₂ q) (List.nodup_cons.mp hnodup).2⟩
    intro heq
    have h1 := spec.edgeColor_spec h₁
    have h2 := spec.edgeColor_spec h₂
    rw [← heq] at h2
    have hback : spec.fullTurn (spec.edgeColor h₁) (spec.fullTurn (spec.edgeColor h₁) u) = u :=
      spec.toColorGraph.invol _ u
    rw [h1.2, h2.2] at hback
    have hmem : s(u, spec.fullTurn (spec.edgeColor h₁) u) ∈
        (SimpleGraph.Walk.cons h₂ q).edges := by
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      left
      rw [h1.2, hback, Sym2.eq_swap]
    have hnot := (List.nodup_cons.mp hnodup).1
    rw [h1.2] at hmem
    exact hnot hmem

/-- **§3.2**: `spec.toColorGraph` is always a forest (acyclic)! -/
theorem isForest_toColorGraph : spec.toColorGraph.IsForest := by
  intro x p hp
  let l := walkColors spec p
  have hl : l.IsChain (· ≠ ·) := walkColors_isChain spec p hp.edges_nodup
  have hpos : 0 < l.length := by
    rw [walkColors_length spec p]; have := hp.three_le_length; omega
  have hend : walkEnd spec l x = x := walkEnd_walkColors spec p
  obtain ⟨hpres, hcoords⟩ := spec.walkEnd_coords x l hl (walkColors_active spec p)
  have hnil := (hcoords RWord.nil).2
  rw [hend, spec.foldr_step_nil l hl] at hnil
  have hdm := congrFun hnil (l.length - 1)
  have hdist : RWord.dist RWord.nil ⟨l, hl⟩ = l.length := RWord.dist_nil ⟨l, hl⟩
  exact x.2.2.2.2 RWord.nil ⟨l, hl⟩ (l.length - 1) x.2.1.1 hpres (by omega) (by omega) hdm

/-- Regularity: if every allowed star has exact degree `d`, then `spec.toColorGraph` is `d`-regular. -/
theorem regular_toColorGraph
    (hreg : ∀ s ∈ spec.allowedStar, (Finset.univ.filter fun c => (s.2 c).isRight).card = d) :
    spec.toColorGraph.Regular d := by
  intro x
  have hstar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
  have hcard := hreg _ hstar
  have hEq : (Finset.univ.filter fun c : spec.Col => x ∈ spec.toColorGraph.active c) =
      (Finset.univ.filter fun c : spec.Col => ((spec.bareStarAt x.1.1 RWord.nil).2 c).isRight) := by
    refine Finset.filter_congr fun c _ => ?_
    simp only [toColorGraph, Set.mem_ofPred_eq, bareStarAt, RWord.neighbor_nil]
    by_cases h : (x.1.1 (RWord.single c)).1 = true <;> simp [h]
  change (Finset.univ.filter fun c : spec.Col => x ∈ spec.toColorGraph.active c).card = d
  rw [hEq]; exact hcard

/-- **§6.4**: Bit-forcing map `S_b` setting free bit `n` (with `n ≥ 1`, so bit 0 is untouched,
or any `n : ℕ` if bit 0 is updated consistently!) to `b` at every present vertex. -/
def forceBit (n : ℕ) (b : Bool) (x : FullTree spec) : FullTree spec :=
  let raw1 : BareRaw spec := fun w =>
    if (x.1.1 w).1 = true then
      ((x.1.1 w).1, (x.1.1 w).2.1, (x.1.1 w).2.2.1, if n = 0 then b else (x.1.1 w).2.2.2)
    else x.1.1 w
  let raw2 : RWord spec.Col → ℕ → Bool := fun w m =>
    if (x.1.1 w).1 = true then (if m = n then b else x.1.2.1 w m) else false
  ⟨(raw1, raw2, x.1.2.2), by
    have hpres : ∀ w, (raw1 w).1 = (x.1.1 w).1 := fun w => by
      simp only [raw1]; split_ifs with h <;> simp [h]
    have hvt : ∀ w, (raw1 w).2.1 = (x.1.1 w).2.1 := fun w => by
      simp only [raw1]; split_ifs with h <;> simp
    have hem : ∀ w, (raw1 w).2.2.1 = (x.1.1 w).2.2.1 := fun w => by
      simp only [raw1]; split_ifs with h <;> simp
    have hstar : ∀ w, spec.bareStarAt raw1 w = spec.bareStarAt x.1.1 w := fun w => by
      simp only [bareStarAt, hpres, hvt, hem]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hpres]; exact x.2.1.1
    · rw [hem]; exact x.2.1.2.1
    · intro w hw0 hp; rw [hpres] at hp ⊢; exact x.2.1.2.2.1 w hw0 hp
    · intro w hf
      rw [hpres] at hf
      simp only [raw1, hf, Bool.false_eq_true, ↓reduceIte]
      exact x.2.1.2.2.2.1 w hf
    · intro w hp; rw [hpres] at hp; rw [hstar]; exact x.2.1.2.2.2.2 w hp
    · intro w
      by_cases hp : (x.1.1 w).1 = true
      · simp only [raw1, raw2, hp]
        by_cases hn : n = 0
        · simp [hn]
        · have hn' : (0 : ℕ) ≠ n := Ne.symm hn
          simp [hn, hn', x.2.2.1 w]
      · have hf : (x.1.1 w).1 = false := Bool.eq_false_iff.mpr hp
        simp only [raw1, raw2, hp]
        exact (x.2.1.2.2.2.1 w hf).2.2.symm
    · intro w hf
      rw [hpres] at hf
      exact ⟨fun m => by simp [raw2, hf], (x.2.2.2.1 w hf).2⟩
    · intro u v j hu hv hpos hle
      rw [hpres] at hu hv
      exact x.2.2.2.2 u v j hu hv hpos hle⟩

theorem continuous_forceBit (n : ℕ) (b : Bool) : Continuous (spec.forceBit n b) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ((continuous_snd.comp continuous_snd).comp continuous_subtypeVal))
  · refine continuous_pi fun w => ?_
    have hc_p : Continuous (fun x : FullTree spec => (x.1.1 w).1) :=
      continuous_fst.comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))
    have hc_all : Continuous (fun x : FullTree spec => x.1.1 w) :=
      (continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal)
    have hU : IsClopen {x : FullTree spec | (x.1.1 w).1 = true} :=
      ⟨isClosed_singleton.preimage hc_p, (isOpen_discrete ({true} : Set Bool)).preimage hc_p⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x.1.1 w).1 = true
    · have hEq : (fun y : FullTree spec =>
          if (y.1.1 w).1 = true then
            ((y.1.1 w).1, (y.1.1 w).2.1, (y.1.1 w).2.2.1, if n = 0 then b else (y.1.1 w).2.2.2)
          else y.1.1 w) =ᶠ[nhds x]
          (fun y => ((y.1.1 w).1, (y.1.1 w).2.1, (y.1.1 w).2.2.1, if n = 0 then b else (y.1.1 w).2.2.2)) := by
        filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        change (y.1.1 w).1 = true at hy; simp [hy]
      have hcont : Continuous (fun y : FullTree spec =>
          ((y.1.1 w).1, (y.1.1 w).2.1, (y.1.1 w).2.2.1, if n = 0 then b else (y.1.1 w).2.2.2)) :=
        hc_p.prodMk (((continuous_fst.comp continuous_snd).comp hc_all).prodMk
          (((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp hc_all).prodMk
            (by split_ifs; exact continuous_const; exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp hc_all)))
      exact hcont.continuousAt.congr hEq.symm
    · have hEq : (fun y : FullTree spec =>
          if (y.1.1 w).1 = true then
            ((y.1.1 w).1, (y.1.1 w).2.1, (y.1.1 w).2.2.1, if n = 0 then b else (y.1.1 w).2.2.2)
          else y.1.1 w) =ᶠ[nhds x] (fun y => y.1.1 w) := by
        filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [show (y.1.1 w).1 ≠ true from hy]
      exact hc_all.continuousAt.congr hEq.symm
  · refine continuous_pi fun w => continuous_pi fun m => ?_
    have hc_p : Continuous (fun x : FullTree spec => (x.1.1 w).1) :=
      continuous_fst.comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))
    have hc_b : Continuous (fun x : FullTree spec => x.1.2.1 w m) :=
      (continuous_apply m).comp ((continuous_apply w).comp ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal))
    have hU : IsClopen {x : FullTree spec | (x.1.1 w).1 = true} :=
      ⟨isClosed_singleton.preimage hc_p, (isOpen_discrete ({true} : Set Bool)).preimage hc_p⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x.1.1 w).1 = true
    · have hEq : (fun y : FullTree spec => if (y.1.1 w).1 = true then (if m = n then b else y.1.2.1 w m) else false) =ᶠ[nhds x]
          (fun y => if m = n then b else y.1.2.1 w m) := by
        filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        change (y.1.1 w).1 = true at hy; simp [hy]
      have hcont : Continuous (fun y : FullTree spec => if m = n then b else y.1.2.1 w m) := by
        split_ifs; exact continuous_const; exact hc_b
      exact hcont.continuousAt.congr hEq.symm
    · have hEq : (fun y : FullTree spec => if (y.1.1 w).1 = true then (if m = n then b else y.1.2.1 w m) else false) =ᶠ[nhds x]
          fun _ => false := by
        filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [show (y.1.1 w).1 ≠ true from hy]
      exact continuousAt_const.congr hEq.symm

theorem forceBit_comm_turn (n : ℕ) (b : Bool) (c : spec.Col) (x : FullTree spec) :
    spec.forceBit n b (spec.fullTurn c x) = spec.fullTurn c (spec.forceBit n b x) := by
  apply Subtype.ext
  have hact_eq : ((spec.forceBit n b x).1.1 (RWord.single c)).1 = (x.1.1 (RWord.single c)).1 := by
    simp only [forceBit]; split_ifs with h <;> simp [h]
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · have hact' : ((spec.forceBit n b x).1.1 (RWord.single c)).1 = true := hact_eq.trans hact
    rw [spec.fullTurn_val_of_active c hact']
    have hft := spec.fullTurn_val_of_active c hact
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext w
      simp only [forceBit, hft, fullRerootRaw, bareRerootRaw]
      have he_eq : RWord.rerootEdge default c
          (fun u => (if (x.1.1 u).1 = true then
            ((x.1.1 u).1, (x.1.1 u).2.1, (x.1.1 u).2.2.1, if n = 0 then b else (x.1.1 u).2.2.2)
          else x.1.1 u).2.2.1) w = RWord.rerootEdge default c (fun u => (x.1.1 u).2.2.1) w := by
        congr 1; funext u; split_ifs <;> rfl
      rw [he_eq]
      by_cases hp : (x.1.1 (w.step c)).1 = true <;> simp [hp]
    · funext w m
      simp only [forceBit, hft, fullRerootRaw, bareRerootRaw]
    · simp only [forceBit, hft, fullRerootRaw]
  · have hact' : ((spec.forceBit n b x).1.1 (RWord.single c)).1 ≠ true := by rw [hact_eq]; exact hact
    rw [spec.fullTurn_of_not_active c hact, spec.fullTurn_of_not_active c hact']

end TreeSpec
end Paper3
