import Paper3.StarJoining
import Paper3.LoadTrim
import Paper3.Martin
import Paper3.NonrigidChoice

/-!
# Paper 3, Appendix A.3 (Lemma A.3): Integer edge games

Proves **Lemma A.3** directly on the one-bit tree space `OneBit spec` (Appendix A.2–A.3) with
signed integer lower/upper star bounds (`lemmaA3_integer`). The Borel score on plays
(`signed_score_borel`) gives all threshold events. `lemmaA3` gives every edge kind a value, also
the kinds that occur in no allowed star. Restricting loads to `OneBit spec` gives
the `FullTree` version with natural bounds used in §3.4 (`lemmaA3_edge_games`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

/-- The closed invariant subspace of Appendix A.2 on which all free bits after the first vanish. -/
abbrev OneBit {d : ℕ} (spec : TreeSpec d) :=
  {t : FullTree spec // ∀ w n, 0 < n → t.1.2.1 w n = false}

/-- `OneBit spec` is closed in `FullTree spec` (Appendix A.2). -/
theorem isClosed_oneBit {d : ℕ} (spec : TreeSpec d) :
    IsClosed {t : FullTree spec | ∀ w n, 0 < n → t.1.2.1 w n = false} := by
  have hEq : {t : FullTree spec | ∀ w n, 0 < n → t.1.2.1 w n = false} =
      ⋂ (w : RWord spec.Col) (n : ℕ) (_ : 0 < n), {t : FullTree spec | t.1.2.1 w n = false} := by
    ext t; simp
  rw [hEq]
  refine isClosed_iInter fun w => isClosed_iInter fun n => isClosed_iInter fun _ => ?_
  have hcont : Continuous (fun t : FullTree spec => t.1.2.1 w n) :=
    (continuous_apply n).comp ((continuous_apply w).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))
  exact isClosed_eq hcont continuous_const

instance instCompactOneBit {d : ℕ} (spec : TreeSpec d) : CompactSpace (OneBit spec) :=
  isCompact_iff_compactSpace.mp (isClosed_oneBit spec).isCompact

instance instTotallyDisconnectedOneBit {d : ℕ} (spec : TreeSpec d) :
    TotallyDisconnectedSpace (OneBit spec) :=
  inferInstance

/-- `OneBit spec` is invariant under every rerooting turn `fullTurn c` (Appendix A.2). -/
theorem fullTurn_mem_oneBit {d : ℕ} (spec : TreeSpec d) (c : spec.Col)
    {t : FullTree spec} (ht : ∀ w n, 0 < n → t.1.2.1 w n = false) :
    ∀ w n, 0 < n → (spec.fullTurn c t).1.2.1 w n = false := by
  intro w n hn
  by_cases hact : (t.1.1 (RWord.single c)).1 = true
  · rw [spec.fullTurn_val_of_active c hact]
    exact ht (w.step c) n hn
  · simp [TreeSpec.fullTurn, hact, ht w n hn]

/-- Appendix A.3. The integer score on a tree rooted at the first end of the edge.
The two exceptional scores test the choices made at opposite ends of a nonrigid edge. -/
def signedScore {d : ℕ} (spec : TreeSpec d) (k : ℕ) (ℓ : OneBit spec → spec.Col → ℕ)
    (ι₁ : BareTree spec → OneBit spec) (a_nr : BareTree spec → spec.Col)
    {s : Bool} (κ : EdgeKind spec s) (t : BareTree spec) : ℤ :=
  if spec.IsRigid t then (ℓ (ι₁ t) κ.col : ℤ)
  else if a_nr t = κ.col then ((k + 1 : ℕ) : ℤ)
  else if a_nr (spec.bareTurn κ.col t) = κ.col then -1
  else 0

/-- Appendix A.3. For a fixed edge kind the entire signed score is Borel on plays,
including the distinction between scores `-1` and `0` on nonrigid trees. -/
theorem signed_score_borel {d : ℕ} (spec : TreeSpec d)
    [MeasurableSpace (FullTree spec)]
    [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)]
    [TopologicalSpace (Move spec)] [DiscreteTopology (Move spec)]
    [MeasurableSpace ((ℕ → Move spec) × (ℕ → Move spec))]
    [BorelSpace ((ℕ → Move spec) × (ℕ → Move spec))]
    {s : Bool} (κ : EdgeKind spec s) (k : ℕ)
    (ℓ : OneBit spec → spec.Col → ℕ) (hborel : IsBorelMap ℓ)
    (ι₁ : BareTree spec → OneBit spec) (hι₁ : Measurable ι₁)
    (a_nr : BareTree spec → spec.Col) (ha_borel : IsBorelMap a_nr) :
    Measurable fun q : (ℕ → Move spec) × (ℕ → Move spec) =>
      spec.signedScore k ℓ ι₁ a_nr κ (spec.glue κ q.1 q.2) := by
  have hr : Measurable fun t => (ℓ (ι₁ t) κ.col : ℤ) := by
    have f : Measurable (fun x => ℓ x κ.col) := isBorelMap_iff_measurable.mp (hborel.eval κ.col)
    exact (measurable_of_countable (f := fun n : ℕ => (n : ℤ))).comp (f.comp hι₁)
  have ha : MeasurableSet {t : BareTree spec | a_nr t = κ.col} := ha_borel κ.col
  have hb : MeasurableSet {t : BareTree spec | a_nr (spec.bareTurn κ.col t) = κ.col} :=
    (spec.bareTurn κ.col).continuous.measurable ha
  have hscore : Measurable (spec.signedScore k ℓ ι₁ a_nr κ) :=
    Measurable.ite spec.measurableSet_isRigid hr
      (Measurable.ite ha measurable_const (Measurable.ite hb measurable_const measurable_const))
  exact hscore.comp (spec.continuous_glue κ).measurable

/-- **Lemma A.3 (integer edge games, Appendix A.3)**: On the one-bit space `OneBit spec`
with finite discrete edge marks `spec.E`, given any side `s : Bool`, bound `k : ℕ`, signed
integer lower bounds `lo` on side-`s` stars and upper bounds `hi` on side-`!s` stars, and a
Borel valid load `ℓ` in `{0, ..., k}` on `OneBit spec` obeying `lo` and `hi`, there exists a
single table `val : EdgeKind spec s → ℕ` (with `val κ ≤ k`) obeying `lo` and `hi` on every
allowed star. -/
theorem lemmaA3_integer {d : ℕ} (spec : TreeSpec d)
    [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] [Nonempty spec.Col]
    [MeasurableSpace (FullTree spec)] [BorelSpace (FullTree spec)]
    (s : Bool) (k : ℕ) (lo hi : spec.StarData → ℤ)
    (ℓ : OneBit spec → spec.Col → ℕ)
    (hoff : ∀ (x : OneBit spec) c, x.val ∉ spec.toColorGraph.active c → ℓ x c = 0)
    (hsym : ∀ (x y : OneBit spec) c, x.val ∈ spec.toColorGraph.active c →
      y.val = spec.fullTurn c x.val → ℓ y c = ℓ x c)
    (hborel : IsBorelMap ℓ) (hle : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x : OneBit spec, spec.toColorGraph.side x.val = s →
      lo (spec.bareStarAt x.val.1.1 RWord.nil) ≤ ((∑ c, ℓ x c : ℕ) : ℤ))
    (hhi : ∀ x : OneBit spec, spec.toColorGraph.side x.val = !s →
      ((∑ c, ℓ x c : ℕ) : ℤ) ≤ hi (spec.bareStarAt x.val.1.1 RWord.nil)) :
    ∃ val : EdgeKind spec s → ℕ,
      (∀ κ, val κ ≤ k) ∧
      (∀ st (hst : st ∈ spec.allowedStar) (hside : spec.side st.1 = s),
        lo st ≤ ((∑ i : StarIdx spec st,
          val ⟨i.1, st.1, (spec.starEnd st i).1, (spec.starEnd st i).2,
            hside, by
              have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
              rw [hside] at hbip; exact hbip,
            ⟨st, hst, rfl, spec.starEnd_spec st i⟩⟩ : ℕ) : ℤ)) ∧
      (∀ st (hst : st ∈ spec.allowedStar) (hside : spec.side st.1 = !s),
        ((∑ i : StarIdx spec st,
          val ⟨i.1, (spec.starEnd st i).1, st.1, (spec.starEnd st i).2,
            by
              have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
              rw [hside, Bool.not_not] at hbip; exact hbip,
            hside, (spec.extHR st hst i).hex⟩ : ℕ) : ℤ) ≤ hi st) := by
  let : MeasurableSpace (BareTree spec) := borel (BareTree spec)
  have : BorelSpace (BareTree spec) := ⟨rfl⟩
  let : TopologicalSpace (Move spec) := ⊥
  have : DiscreteTopology (Move spec) := ⟨rfl⟩
  obtain ⟨s₀, hs₀⟩ := spec.nonempty_allowedStar
  have : Nonempty (Move spec) := ⟨⟨0, fun _ => (s₀, false)⟩⟩
  -- Dummy element of `OneBit spec` for nonrigid fallback (never read on rigid trees).
  obtain ⟨xFull₀, _⟩ := spec.exists_fullTree_with_rootStar s₀ hs₀
  let x₀ : OneBit spec :=
    ⟨⟨(xFull₀.1.1, fun w n => if n = 0 then xFull₀.1.2.1 w 0 else false, xFull₀.1.2.2), by
      refine ⟨xFull₀.2.1, fun w => xFull₀.2.2.1 w, ?_, xFull₀.2.2.2.2⟩
      intro w hw
      obtain ⟨a, b⟩ := xFull₀.2.2.2.1 w hw
      exact ⟨fun n => by simp [a], b⟩⟩, fun w n hn => ite_eq_right hn.ne'⟩
  -- Step 1: Obtain `ι` (Lemma A.2, landing in `OneBit spec` on rigid trees) and `a_nr` (Lemma A.1).
  obtain ⟨ι, hι_meas, hι_forget, hι_oneBit, hι_comm⟩ := spec.lemmaA2_mark_rigid
  obtain ⟨a_nr, ha_borel, ha_act, ha_nb, ha_per⟩ := spec.lemmaA1_nonrigid_choice
  let ι₁ (t : BareTree spec) : OneBit spec :=
    if h : spec.IsRigid t then ⟨ι t, hι_oneBit t h⟩ else x₀
  have hι₁ : Measurable ι₁ := by
    apply Measurable.subtype_mk
    change Measurable fun t => (ι₁ t).val
    have e : (fun t => (ι₁ t).val) = fun t => if spec.IsRigid t then ι t else x₀.val := by
      funext t
      by_cases h : spec.IsRigid t <;> simp [ι₁, h]
    rw [e]
    exact Measurable.ite spec.measurableSet_isRigid hι_meas measurable_const
  -- Step 2: Use the signed score on the tree determined by the play.
  let scoreTree := spec.signedScore k ℓ ι₁ a_nr (s := s)
  let p : EdgeGame.Score (EdgeKind spec s) (Move spec) :=
    fun κ a b => scoreTree κ (spec.glue κ a b)
  -- Step 3: Verify `EdgeGame.Conditions p k` (non-periodic `sqBit` bounds first, then determinacy).
  have hCond : EdgeGame.Conditions p k := by
    refine ⟨?_, ?_, ?_⟩
    · intro κ
      refine ⟨fun r _ => spec.sqMoves κ.half0 r, fun b => ?_⟩
      change 0 ≤ scoreTree κ (spec.glue κ (spec.sqMoves κ.half0) b)
      set T := spec.glue κ (spec.sqMoves κ.half0) b
      simp only [scoreTree, signedScore]
      split_ifs with hrig h1 h2
      · exact Int.natCast_nonneg _
      · exact Int.natCast_nonneg _
      · exfalso
        have hact_T : (T.1 (RWord.single κ.col)).1 = true := spec.glue_active_col κ _ _
        let T' := spec.bareTurn κ.col T
        have hnr' : ¬ spec.IsRigid T' := by rwa [spec.isRigid_bareTurn κ.col hact_T]
        obtain ⟨w, N, per, hpos, hlen, hpres, _, hhead, hper⟩ :=
          spec.nonrigid_ray_eventually_periodic a_nr ha_act ha_nb ha_per hnr'
        apply not_eventually_periodic_sqBit
        refine ⟨N, per, hpos, fun n hn => ?_⟩
        have hbit : ∀ m, (T'.1 (w (m + 1))).2.2.2 = sqBit m := fun m => by
          have hwm_head : (w (m + 1)).1.head? = some κ.col := by rw [hhead m, h2]
          let u := (w (m + 1)).step κ.col
          have hu_len : u.1.length = m := by
            cases hw : (w (m + 1)).1 with
            | nil => rw [hw] at hwm_head; simp at hwm_head
            | cons c rest =>
              have hc : c = κ.col := Option.some.inj (by simpa [hw] using hwm_head)
              have hl := hlen (m + 1); rw [hw] at hl
              simp [u, RWord.step, hw, hc, RWord.stepList] at hl ⊢; omega
          have hu_hh : u.1.head? ≠ some κ.col := by
            cases hw : (w (m + 1)).1 with
            | nil => rw [hw] at hwm_head; simp at hwm_head
            | cons c rest =>
              cases rest with
              | nil =>
                have hc : c = κ.col := Option.some.inj (by simpa [hw] using hwm_head)
                simp [u, RWord.step, hw, hc, RWord.stepList]
              | cons b bs =>
                have hc : c = κ.col := Option.some.inj (by simpa [hw] using hwm_head)
                have hcb : c ≠ b := (List.isChain_cons_cons.mp (hw ▸ (w (m + 1)).2)).1
                simp [u, RWord.step, hw, hc, RWord.stepList, hc ▸ Ne.symm hcb]
          have hT' : (T'.1 (w (m + 1))).1 = (T.1 u).1 ∧ (T'.1 (w (m + 1))).2.2.2 = (T.1 u).2.2.2 := by
            change ((spec.bareTurn κ.col T).1 (w (m + 1))).1 = _ ∧
              ((spec.bareTurn κ.col T).1 (w (m + 1))).2.2.2 = _
            rw [spec.bareTurn_val_of_active κ.col hact_T]
            simp [bareRerootRaw, u]
          have hu_pres : (T.1 u).1 = true := hT'.1.symm.trans (hpres (m + 1))
          rw [hT'.2]
          change (spec.glueRaw κ (spec.sqMoves κ.half0) b u).2.2.2 = sqBit m
          change (spec.glueRaw κ (spec.sqMoves κ.half0) b u).1 = true at hu_pres
          simp only [glueRaw, hu_hh, ↓reduceIte] at hu_pres ⊢
          cases hhb : halfBuild spec κ.half0 (spec.sqMoves κ.half0) u with
          | none => simp [hhb] at hu_pres
          | some q =>
            rcases q with ⟨st', e', bit'⟩
            rw [spec.halfBuild_sqMoves_bit κ.half0 u hhb, hu_len]
        rw [← hbit (n + per), ← hbit n]
        have heq : n + per + 1 = (n + 1) + per := by omega
        rw [heq]
        exact hper (n + 1) (by omega)
      · exact le_refl 0
    · intro κ
      refine ⟨fun r _ => spec.sqMoves κ.half1 r, fun a => ?_⟩
      change scoreTree κ (spec.glue κ a (spec.sqMoves κ.half1)) ≤ (k : ℤ)
      set T := spec.glue κ a (spec.sqMoves κ.half1)
      simp only [scoreTree, signedScore]
      split_ifs with hrig h1 h2
      · exact_mod_cast hle (ι₁ T) κ.col
      · exfalso
        obtain ⟨w, N, per, hpos, hlen, hpres, _, hhead, hper⟩ :=
          spec.nonrigid_ray_eventually_periodic a_nr ha_act ha_nb ha_per hrig
        apply not_eventually_periodic_sqBit
        refine ⟨N, per, hpos, fun n hn => ?_⟩
        have hbit : ∀ m, (T.1 (w (m + 1))).2.2.2 = sqBit m := fun m => by
          have hwm_head : (w (m + 1)).1.head? = some κ.col := by rw [hhead m, h1]
          let u := (w (m + 1)).step κ.col
          have hu_len : u.1.length = m := by
            cases hw : (w (m + 1)).1 with
            | nil => rw [hw] at hwm_head; simp at hwm_head
            | cons c rest =>
              have hc : c = κ.col := Option.some.inj (by simpa [hw] using hwm_head)
              have hl := hlen (m + 1); rw [hw] at hl
              simp [u, RWord.step, hw, hc, RWord.stepList] at hl ⊢; omega
          have hm_pres : (spec.glueRaw κ a (spec.sqMoves κ.half1) (w (m + 1))).1 = true := hpres (m + 1)
          change (spec.glueRaw κ a (spec.sqMoves κ.half1) (w (m + 1))).2.2.2 = sqBit m
          simp only [glueRaw, hwm_head, ↓reduceIte] at hm_pres ⊢
          change (match halfBuild spec κ.half1 (spec.sqMoves κ.half1) u with
            | none => (false, default, default, false)
            | some (st, e, bit) => (true, st.1, if u = RWord.nil then κ.mark else e, bit)).1 = true at hm_pres
          change (match halfBuild spec κ.half1 (spec.sqMoves κ.half1) u with
            | none => (false, default, default, false)
            | some (st, e, bit) => (true, st.1, if u = RWord.nil then κ.mark else e, bit)).2.2.2 = sqBit m
          cases hhb : halfBuild spec κ.half1 (spec.sqMoves κ.half1) u with
          | none => simp [hhb] at hm_pres
          | some q =>
            rcases q with ⟨st', e', bit'⟩
            rw [spec.halfBuild_sqMoves_bit κ.half1 u hhb, hu_len]
        rw [← hbit (n + per), ← hbit n]
        have heq : n + per + 1 = (n + 1) + per := by omega
        rw [heq]
        exact hper (n + 1) (by omega)
      · omega
      · exact Int.natCast_nonneg k
    · intro κ m _hm
      let A : Set ((ℕ → Move spec) × (ℕ → Move spec)) := {q | ((m + 1 : ℕ) : ℤ) ≤ p κ q.1 q.2}
      have hA_meas : @MeasurableSet ((ℕ → Move spec) × (ℕ → Move spec)) (borel _) A := by
        let : MeasurableSpace ((ℕ → Move spec) × (ℕ → Move spec)) := borel _
        have : BorelSpace ((ℕ → Move spec) × (ℕ → Move spec)) := ⟨rfl⟩
        have hscore := spec.signed_score_borel κ k ℓ hborel ι₁ hι₁ a_nr ha_borel
        exact hscore (show MeasurableSet (Set.Ici ((m + 1 : ℕ) : ℤ)) from measurableSet_Ici)
      rcases GaleStewart.borelDeterminacy_of_countable GaleStewart.martin A hA_meas with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
      · left; exact ⟨σ, fun b => by exact_mod_cast hσ b⟩
      · right; refine ⟨τ, fun a => ?_⟩
        have hnot : ¬ ((m + 1 : ℕ) : ℤ) ≤ p κ a (GaleStewart.againstFirst τ a) := hτ a
        omega
  -- Step 4: Extract the table `val : EdgeKind spec s → ℕ` via `EdgeGame.values`.
  obtain ⟨val, hval⟩ := EdgeGame.values p k hCond
  have hjoint_star : ∀ (st : spec.StarData) (hst : st ∈ spec.allowedStar)
      (u : ℕ → StarIdx spec st → Move spec), spec.bareStarAt (spec.jointRaw st hst u) RWord.nil = st := by
    intro st hst u
    refine Prod.ext (by simp [bareStarAt, jointRaw, RWord.nil]) (funext fun c => ?_)
    simp only [bareStarAt, RWord.neighbor_nil]
    have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    rw [hew]
    simp only [jointRaw, RWord.single]
    by_cases hok : (st.2 c).isRight
    · simp only [hok, ↓reduceDIte]
      obtain ⟨st', bit', h0', _, hvt', _⟩ :=
        spec.halfBuild_nil (spec.extHR st hst ⟨c, hok⟩) (EdgeGame.branch u ⟨c, hok⟩)
      have h0'' : halfBuild spec (spec.extHR st hst ⟨c, hok⟩) (EdgeGame.branch u ⟨c, hok⟩)
          ⟨[], (RWord.single c).2.tail⟩ = some (st', default, bit') := h0'
      rw [h0'']
      have hsp := spec.starEnd_spec st ⟨c, hok⟩
      conv_rhs => rw [hsp]
      simp [hvt', extHR]
    · simp only [hok, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      cases hst2 : st.2 c with
      | inl u0 => rfl
      | inr _ => exact (hok (by simp [hst2])).elim
  refine ⟨val, fun κ => (hval κ).1, ?_, ?_⟩
  · -- Lower-bound stars on side `s`: join Player 1's exterior strategies.
    intro st hst hside
    let κOf (i : StarIdx spec st) : EdgeKind spec s :=
      ⟨i.1, st.1, (spec.starEnd st i).1, (spec.starEnd st i).2, hside, by
        have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
        rw [hside] at hbip; exact hbip, ⟨st, hst, rfl, spec.starEnd_spec st i⟩⟩
    choose τ hτ using fun i : StarIdx spec st => (hval (κOf i)).2.2
    obtain ⟨u, hu⟩ := EdgeGame.join_second (spec.centerView st hst) τ
    have hle_val : ∀ i : StarIdx spec st,
        p (κOf i) (EdgeGame.center (spec.centerView st hst) u i) (EdgeGame.branch u i) ≤ (val (κOf i) : ℤ) :=
      fun i => by rw [hu i]; exact hτ i _
    have hstar_nonempty : Nonempty (StarIdx spec st) := by
      have hdeg := spec.star_deg st hst
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c : spec.Col => (st.2 c).isRight).card)
      exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩⟩
    let i₀ : StarIdx spec st := Classical.arbitrary (StarIdx spec st)
    let T : BareTree spec := spec.glue (κOf i₀) (EdgeGame.center (spec.centerView st hst) u i₀) (EdgeGame.branch u i₀)
    have hT_eq : ∀ i : StarIdx spec st,
        spec.glue (κOf i) (EdgeGame.center (spec.centerView st hst) u i) (EdgeGame.branch u i) = T := fun i => by
      apply Subtype.ext
      change spec.glueRaw (κOf i) _ _ = spec.glueRaw (κOf i₀) _ _
      rw [spec.glueRaw_eq_jointRaw_src st hst hside u i, spec.glueRaw_eq_jointRaw_src st hst hside u i₀]
    have hT_star : spec.bareStarAt T.1 RWord.nil = st := by
      have h1 : T.1 = spec.jointRaw st hst u := spec.glueRaw_eq_jointRaw_src st hst hside u i₀
      rw [h1]; exact hjoint_star st hst u
    have hT_rig : spec.IsRigid T := by
      by_contra hnr
      have hact := ha_act T hnr
      have hmem : (st.2 (a_nr T)).isRight = true := by
        have h := congrFun (congrArg Prod.snd hT_star) (a_nr T)
        simp only [bareStarAt, RWord.neighbor_nil, hact, ↓reduceIte] at h
        rw [← h]; rfl
      let i : StarIdx spec st := ⟨a_nr T, hmem⟩
      have hsc : p (κOf i) (EdgeGame.center (spec.centerView st hst) u i) (EdgeGame.branch u i) =
          ((k + 1 : ℕ) : ℤ) := by
        change scoreTree (κOf i) (spec.glue (κOf i) _ _) = _
        rw [hT_eq i]
        simp [scoreTree, signedScore, hnr, κOf, i]
      have hle := hle_val i
      have hvk := (hval (κOf i)).1
      omega
    have hι₁_val : (ι₁ T).val = ι T := by simp [ι₁, hT_rig]
    have hfg : (ι₁ T).val.1.1 = T.1 := by rw [hι₁_val]; exact congrArg Subtype.val (hι_forget T hT_rig)
    have hload_sum : lo st ≤ ((∑ i : StarIdx spec st, ℓ (ι₁ T) i.1 : ℕ) : ℤ) := by
      have hvt_T : (T.1 RWord.nil).2.1 = st.1 := congrArg Prod.fst hT_star
      have hlo_T := hlo (ι₁ T) (by change spec.side ((ι₁ T).val.1.1 RWord.nil).2.1 = s; rw [hfg, hvt_T]; exact hside)
      rw [hfg, hT_star] at hlo_T
      have hsum_eq : (∑ c : spec.Col, ℓ (ι₁ T) c) = ∑ i : StarIdx spec st, ℓ (ι₁ T) i.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : spec.Col => (st.2 c).isRight)]
        have hzero : (∑ c ∈ Finset.univ.filter (fun c : spec.Col => ¬ (st.2 c).isRight), ℓ (ι₁ T) c) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hnot : ¬ (st.2 c).isRight := (Finset.mem_filter.mp hc).2
          have hinact : (ι₁ T).val ∉ spec.toColorGraph.active c := by
            change ¬ ((ι₁ T).val.1.1 (RWord.single c)).1 = true
            rw [hfg]
            intro hact
            have h := congrFun (congrArg Prod.snd hT_star) c
            simp only [bareStarAt, RWord.neighbor_nil, hact, ↓reduceIte] at h
            exact hnot (by rw [← h]; rfl)
          exact hoff (ι₁ T) c hinact
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩) (fun _ _ => rfl)
      rwa [hsum_eq] at hlo_T
    have hle_each : ∀ i : StarIdx spec st, ℓ (ι₁ T) i.1 ≤ val (κOf i) := fun i => by
      have h1 := hle_val i
      change scoreTree (κOf i) (spec.glue (κOf i) _ _) ≤ _ at h1
      rw [hT_eq i] at h1
      simp only [scoreTree, signedScore, hT_rig, ↓reduceIte, κOf] at h1
      exact_mod_cast h1
    exact hload_sum.trans (Int.ofNat_le.mpr (Finset.sum_le_sum fun i _ => hle_each i))
  · -- Upper-bound stars on side `!s`: join Player 0's exterior strategies.
    intro st hst hside
    let κOf (i : StarIdx spec st) : EdgeKind spec s :=
      ⟨i.1, (spec.starEnd st i).1, st.1, (spec.starEnd st i).2, by
        have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
        rw [hside, Bool.not_not] at hbip; exact hbip, hside, (spec.extHR st hst i).hex⟩
    choose σ hσ using fun i : StarIdx spec st => (hval (κOf i)).2.1
    obtain ⟨u, hu⟩ := EdgeGame.join_first (spec.centerView st hst) σ
    have hge_val : ∀ i : StarIdx spec st,
        (val (κOf i) : ℤ) ≤ p (κOf i) (EdgeGame.branch u i) (EdgeGame.center (spec.centerView st hst) u i) :=
      fun i => by rw [hu i]; exact hσ i _
    have hstar_nonempty : Nonempty (StarIdx spec st) := by
      have hdeg := spec.star_deg st hst
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c : spec.Col => (st.2 c).isRight).card)
      exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩⟩
    let i₀ : StarIdx spec st := Classical.arbitrary (StarIdx spec st)
    let T : BareTree spec := spec.bareTurn i₀.1
      (spec.glue (κOf i₀) (EdgeGame.branch u i₀) (EdgeGame.center (spec.centerView st hst) u i₀))
    have hT_raw : T.1 = spec.jointRaw st hst u := by
      have hact0 := spec.glue_active_col (κOf i₀) (EdgeGame.branch u i₀)
        (EdgeGame.center (spec.centerView st hst) u i₀)
      change (spec.bareTurn i₀.1 (spec.glue (κOf i₀) _ _)).1 = _
      rw [spec.bareTurn_val_of_active i₀.1 hact0]
      exact spec.bareReroot_glueRaw_eq_jointRaw_tgt st hst hside u i₀
    have hT_eq : ∀ i : StarIdx spec st,
        spec.glue (κOf i) (EdgeGame.branch u i) (EdgeGame.center (spec.centerView st hst) u i) =
          spec.bareTurn i.1 T := fun i => by
      have hact_i := spec.glue_active_col (κOf i) (EdgeGame.branch u i)
        (EdgeGame.center (spec.centerView st hst) u i)
      have h1 : spec.bareTurn i.1
          (spec.glue (κOf i) (EdgeGame.branch u i) (EdgeGame.center (spec.centerView st hst) u i)) = T := by
        apply Subtype.ext
        rw [spec.bareTurn_val_of_active i.1 hact_i, hT_raw]
        exact spec.bareReroot_glueRaw_eq_jointRaw_tgt st hst hside u i
      rw [← h1, spec.bareTurn_invol]
    have hT_star : spec.bareStarAt T.1 RWord.nil = st := by
      rw [hT_raw]; exact hjoint_star st hst u
    have hT_act : ∀ i : StarIdx spec st, (T.1 (RWord.single i.1)).1 = true := fun i => by
      have h := congrFun (congrArg Prod.snd hT_star) i.1
      simp only [bareStarAt, RWord.neighbor_nil] at h
      by_contra hf
      simp only [hf, ↓reduceIte] at h
      have := i.2; rw [← h] at this; simp at this
    have hT_rig : spec.IsRigid T := by
      by_contra hnr
      have hact := ha_act T hnr
      have hmem : (st.2 (a_nr T)).isRight = true := by
        have h := congrFun (congrArg Prod.snd hT_star) (a_nr T)
        simp only [bareStarAt, RWord.neighbor_nil, hact, ↓reduceIte] at h
        rw [← h]; rfl
      let i : StarIdx spec st := ⟨a_nr T, hmem⟩
      have hnr_i : ¬ spec.IsRigid (spec.bareTurn i.1 T) := by
        rwa [spec.isRigid_bareTurn i.1 (hT_act i)]
      have hnb_i : a_nr (spec.bareTurn i.1 T) ≠ i.1 := ha_nb T hnr
      have hback_i : a_nr (spec.bareTurn i.1 (spec.bareTurn i.1 T)) = i.1 := by
        rw [spec.bareTurn_invol]
      have hsc : p (κOf i) (EdgeGame.branch u i) (EdgeGame.center (spec.centerView st hst) u i) = -1 := by
        change scoreTree (κOf i) (spec.glue (κOf i) _ _) = _
        rw [hT_eq i]
        simp [scoreTree, signedScore, hnr_i, hnb_i, hback_i, κOf]
      have hge := hge_val i
      omega
    have hι₁_val : (ι₁ T).val = ι T := by simp [ι₁, hT_rig]
    have hfg : (ι₁ T).val.1.1 = T.1 := by rw [hι₁_val]; exact congrArg Subtype.val (hι_forget T hT_rig)
    have hge_each : ∀ i : StarIdx spec st, val (κOf i) ≤ ℓ (ι₁ T) i.1 := fun i => by
      have h1 := hge_val i
      change _ ≤ scoreTree (κOf i) (spec.glue (κOf i) _ _) at h1
      rw [hT_eq i] at h1
      have hrig_i : spec.IsRigid (spec.bareTurn i.1 T) := (spec.isRigid_bareTurn i.1 (hT_act i)).mpr hT_rig
      simp only [scoreTree, signedScore, hrig_i, ↓reduceIte, κOf] at h1
      have hact_full : (ι₁ T).val ∈ spec.toColorGraph.active i.1 := by
        change ((ι₁ T).val.1.1 (RWord.single i.1)).1 = true
        rw [hfg]; exact hT_act i
      have hturn_eq : (ι₁ (spec.bareTurn i.1 T)).val = spec.fullTurn i.1 (ι₁ T).val := by
        simp only [ι₁, dite_eq_left hrig_i, hι₁_val]
        exact hι_comm T i.1 hT_rig (hT_act i)
      rw [hsym (ι₁ T) (ι₁ (spec.bareTurn i.1 T)) i.1 hact_full hturn_eq] at h1
      exact_mod_cast h1
    have hload_sum : ((∑ i : StarIdx spec st, ℓ (ι₁ T) i.1 : ℕ) : ℤ) ≤ hi st := by
      have hvt_T : (T.1 RWord.nil).2.1 = st.1 := congrArg Prod.fst hT_star
      have hhi_T := hhi (ι₁ T) (by change spec.side ((ι₁ T).val.1.1 RWord.nil).2.1 = !s; rw [hfg, hvt_T]; exact hside)
      rw [hfg, hT_star] at hhi_T
      have hsum_eq : (∑ c : spec.Col, ℓ (ι₁ T) c) = ∑ i : StarIdx spec st, ℓ (ι₁ T) i.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : spec.Col => (st.2 c).isRight)]
        have hzero : (∑ c ∈ Finset.univ.filter (fun c : spec.Col => ¬ (st.2 c).isRight), ℓ (ι₁ T) c) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hnot : ¬ (st.2 c).isRight := (Finset.mem_filter.mp hc).2
          have hinact : (ι₁ T).val ∉ spec.toColorGraph.active c := by
            change ¬ ((ι₁ T).val.1.1 (RWord.single c)).1 = true
            rw [hfg]
            intro hact
            have h := congrFun (congrArg Prod.snd hT_star) c
            simp only [bareStarAt, RWord.neighbor_nil, hact, ↓reduceIte] at h
            exact hnot (by rw [← h]; rfl)
          exact hoff (ι₁ T) c hinact
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩) (fun _ _ => rfl)
      rwa [hsum_eq] at hhi_T
    exact (Int.ofNat_le.mpr (Finset.sum_le_sum fun i _ => hge_each i)).trans hload_sum

/-- Appendix A.3. The sum of a table over the edges of a star. An edge kind is a color with the type
at its end on side `s`, the type at its other end and the edge data. -/
def kindSum {d : ℕ} (spec : TreeSpec d) (s : Bool)
    (val : spec.Col × spec.VType × spec.VType × spec.E → ℕ) (st : spec.StarData) : ℕ :=
  ∑ c, match st.2 c with
    | Sum.inl _ => 0
    | Sum.inr (t, e) => if spec.side st.1 = s then val (c, st.1, t, e) else val (c, t, st.1, e)

theorem kindSum_eq {d : ℕ} (spec : TreeSpec d) (s : Bool)
    (val : spec.Col × spec.VType × spec.VType × spec.E → ℕ) (st : spec.StarData) :
    kindSum spec s val st = ∑ i : StarIdx spec st,
      if spec.side st.1 = s then val (i.1, st.1, (spec.starEnd st i).1, (spec.starEnd st i).2)
      else val (i.1, (spec.starEnd st i).1, st.1, (spec.starEnd st i).2) := by
  symm
  refine Finset.sum_of_injOn (fun i => i.1) Subtype.val_injective.injOn (by simp) ?_ ?_
  · intro c _ hc
    cases h : st.2 c with
    | inl u => rfl
    | inr p => exact (hc ⟨⟨c, by simp [h]⟩, by simp, rfl⟩).elim
  · intro i _
    simp only [spec.starEnd_spec st i]

/-- **Lemma A.3 (Appendix A.3) as printed**: Every edge kind gets one value in `{0, …, k}` such that
the values obey the bound `b` of every allowed star. It is a lower bound for the stars centered on
side `s` and an upper bound for the others. The kinds that occur in no allowed star get the value
zero. -/
theorem lemmaA3 {d : ℕ} (spec : TreeSpec d)
    [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] [Nonempty spec.Col]
    [MeasurableSpace (FullTree spec)] [BorelSpace (FullTree spec)]
    (s : Bool) (k : ℕ) (b : spec.StarData → ℤ)
    (ℓ : OneBit spec → spec.Col → ℕ)
    (hoff : ∀ (x : OneBit spec) c, x.val ∉ spec.toColorGraph.active c → ℓ x c = 0)
    (hsym : ∀ (x y : OneBit spec) c, x.val ∈ spec.toColorGraph.active c →
      y.val = spec.fullTurn c x.val → ℓ y c = ℓ x c)
    (hborel : IsBorelMap ℓ) (hle : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x : OneBit spec, spec.toColorGraph.side x.val = s →
      b (spec.bareStarAt x.val.1.1 RWord.nil) ≤ ((∑ c, ℓ x c : ℕ) : ℤ))
    (hhi : ∀ x : OneBit spec, spec.toColorGraph.side x.val = !s →
      ((∑ c, ℓ x c : ℕ) : ℤ) ≤ b (spec.bareStarAt x.val.1.1 RWord.nil)) :
    ∃ val : spec.Col × spec.VType × spec.VType × spec.E → ℕ,
      (∀ κ, val κ ≤ k) ∧
      ∀ st ∈ spec.allowedStar,
        (spec.side st.1 = s → b st ≤ kindSum spec s val st) ∧
        (spec.side st.1 = !s → (kindSum spec s val st : ℤ) ≤ b st) := by
  obtain ⟨val, hk, h₀, h₁⟩ := spec.lemmaA3_integer s k b b ℓ hoff hsym hborel hle hlo hhi
  let v : spec.Col × spec.VType × spec.VType × spec.E → ℕ := fun κ =>
    if h : spec.side κ.2.1 = s ∧ spec.side κ.2.2.1 = !s ∧
        ∃ st ∈ spec.allowedStar, st.1 = κ.2.1 ∧ st.2 κ.1 = Sum.inr (κ.2.2.1, κ.2.2.2)
    then val ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2, h.1, h.2.1, h.2.2⟩ else 0
  refine ⟨v, fun κ => ?_, fun st hst => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only [v]
    split
    · exact hk _
    · exact Nat.zero_le _
  · rw [kindSum_eq]
    refine (h₀ st hst hs).trans (le_of_eq (congrArg Nat.cast (Finset.sum_congr rfl fun i _ => ?_)))
    have hb := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
    rw [hs] at hb
    rw [ite_eq_left hs]
    dsimp only [v]
    rw [dite_eq_left ⟨hs, hb, st, hst, rfl, spec.starEnd_spec st i⟩]
  · rw [kindSum_eq]
    refine (le_of_eq (congrArg Nat.cast (Finset.sum_congr rfl fun i _ => ?_))).trans (h₁ st hst hs)
    have hb := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
    rw [hs, Bool.not_not] at hb
    rw [ite_eq_right (by rw [hs]; cases s <;> decide)]
    dsimp only [v]
    rw [dite_eq_left ⟨hb, hs, (spec.extHR st hst i).hex⟩]

/-- **§3.4 specialization of Lemma A.3**: Restricting a Borel valid load `ℓ` on `FullTree spec`
with `ℕ`-valued star bounds `lo, hi` to the closed one-bit subspace `OneBit spec` yields a
finite table `val : EdgeKind spec s → ℕ` obeying all star bounds simultaneously. -/
theorem lemmaA3_edge_games {d : ℕ} (spec : TreeSpec d)
    [Fintype spec.E] [DecidableEq spec.E] [DiscreteTopology spec.E] [Nonempty spec.Col]
    [MeasurableSpace (FullTree spec)] [BorelSpace (FullTree spec)]
    (s : Bool) (k : ℕ)
    (lo hi : spec.StarData → ℕ)
    (ℓ : FullTree spec → spec.Col → ℕ)
    (hvalid : spec.toColorGraph.ValidLoad ℓ)
    (hborel : IsBorelMap ℓ)
    (hle_k : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x, spec.side (x.1.1 RWord.nil).2.1 = s →
      lo (spec.bareStarAt x.1.1 RWord.nil) ≤ ∑ c : spec.Col, ℓ x c)
    (hhi : ∀ x, spec.side (x.1.1 RWord.nil).2.1 = !s →
      ∑ c : spec.Col, ℓ x c ≤ hi (spec.bareStarAt x.1.1 RWord.nil)) :
    ∃ val : EdgeKind spec s → ℕ,
      (∀ κ, val κ ≤ k) ∧
      (∀ st (hst : st ∈ spec.allowedStar) (hside : spec.side st.1 = s),
        lo st ≤ ∑ i : StarIdx spec st,
          val ⟨i.1, st.1, (spec.starEnd st i).1, (spec.starEnd st i).2,
            hside, by
              have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
              rw [hside] at hbip; exact hbip,
            ⟨st, hst, rfl, spec.starEnd_spec st i⟩⟩) ∧
      (∀ st (hst : st ∈ spec.allowedStar) (hside : spec.side st.1 = !s),
        (∑ i : StarIdx spec st,
          val ⟨i.1, (spec.starEnd st i).1, st.1, (spec.starEnd st i).2,
            by
              have hbip := spec.star_bipartite st hst i.1 _ _ (spec.starEnd_spec st i)
              rw [hside, Bool.not_not] at hbip; exact hbip,
            hside, (spec.extHR st hst i).hex⟩) ≤ hi st) := by
  obtain ⟨val, hvk, hlo', hhi'⟩ := spec.lemmaA3_integer s k
    (fun st => (lo st : ℤ)) (fun st => (hi st : ℤ)) (fun x => ℓ x.1)
    (fun x c h => hvalid.off x.1 c h)
    (fun x y c hact hy => by rw [hy]; exact hvalid.symm x.1 c hact)
    (fun a => continuous_subtypeVal.measurable (hborel a))
    (fun x c => hle_k x.1 c)
    (fun x hx => Int.ofNat_le.mpr (hlo x.1 hx))
    (fun x hx => Int.ofNat_le.mpr (hhi x.1 hx))
  exact ⟨val, hvk,
    fun st hst hside => Int.ofNat_le.mp (hlo' st hst hside),
    fun st hst hside => Int.ofNat_le.mp (hhi' st hst hside)⟩

end TreeSpec
end Paper3
