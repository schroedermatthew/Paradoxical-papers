import Paper3.BareTreeWalks

/-!
# Paper 3, Appendix A.2: Borel proper distance coloring on rigid trees

Constructs a Borel proper `(j + 1)`-distance coloring on rigid bare trees
(`exists_borel_distMark_root`) by greedy coloring over countable separating ball-prefix classes.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

section FiniteEdge
variable [Fintype spec.E] [DiscreteTopology spec.E]

/-! ### Lemma A.2: Borel distance marking on rigid trees -/

/-- Greedy distance coloring by the least unused color in successive independent classes `C m`. -/
private def greedyDistColor {d : ℕ} (spec : TreeSpec d) (j : ℕ)
    (C : ℕ → BareTree spec → Prop) :
    ℕ → BareTree spec → Option (Fin (RWord.paletteSize d (j + 1)))
  | 0, _ => none
  | m + 1, t =>
    match greedyDistColor spec j C m t with
    | some c => some c
    | none =>
      if C m t then
        let B := (RWord.ballFinset (Col := spec.Col) (j + 1)).erase RWord.nil
        let used : Finset (Fin (RWord.paletteSize d (j + 1))) :=
          Finset.univ.filter fun c =>
            ∃ w ∈ B, (t.1 w).1 = true ∧ greedyDistColor spec j C m (bareWalkEnd spec w.1 t) = some c
        if h : (Finset.univ \ used).Nonempty then some ((Finset.univ \ used).min' h)
        else some ⟨0, RWord.paletteSize_pos d (j + 1)⟩
      else none

private theorem isLocallyConstant_greedyDistColor {d : ℕ} (spec : TreeSpec d) (j : ℕ)
    (C : ℕ → BareTree spec → Prop) (hC : ∀ m, IsClopen {t | C m t}) (m : ℕ) :
    IsLocallyConstant (greedyDistColor spec j C m) := by
  induction m with
  | zero => exact IsLocallyConstant.const none
  | succ k ih =>
    let P := RWord.paletteSize d (j + 1)
    let B := (RWord.ballFinset (Col := spec.Col) (j + 1)).erase RWord.nil
    let F (t : BareTree spec) :
        Option (Fin P) × Bool × ((w : B) → Bool × Option (Fin P)) :=
      (greedyDistColor spec j C k t, decide (C k t),
        fun w => ((t.1 w.1).1, greedyDistColor spec j C k (bareWalkEnd spec w.1.1 t)))
    have hdec_lc : IsLocallyConstant (fun t : BareTree spec => decide (C k t)) := by
      have := locallyConstant_if (hC k) (IsLocallyConstant.const true) (IsLocallyConstant.const false)
      convert this using 1
      funext t; by_cases h : C k t <;> simp [h]
    have hpi_lc : IsLocallyConstant (fun t : BareTree spec =>
        fun w : B => ((t.1 w.1).1, greedyDistColor spec j C k (bareWalkEnd spec w.1.1 t))) := by
      apply locallyConstant_pi
      intro w
      have h1 : IsLocallyConstant (fun t : BareTree spec => (t.1 w.1).1) :=
        (IsLocallyConstant.iff_continuous _).mpr
          (continuous_fst.comp ((continuous_apply w.1).comp continuous_subtypeVal))
      have h2 : IsLocallyConstant (fun t : BareTree spec =>
          greedyDistColor spec j C k (bareWalkEnd spec w.1.1 t)) :=
        ih.comp_continuous (spec.continuous_bareWalkEnd w.1.1)
      exact h1.prodMk h2
    have hF_lc : IsLocallyConstant F := ih.prodMk (hdec_lc.prodMk hpi_lc)
    let stepMap (p : Option (Fin P) × Bool × ((w : B) → Bool × Option (Fin P))) : Option (Fin P) :=
      match p.1 with
      | some c => some c
      | none =>
        if p.2.1 = true then
          let used : Finset (Fin P) :=
            Finset.univ.filter fun c => ∃ w : B, (p.2.2 w).1 = true ∧ (p.2.2 w).2 = some c
          if h : (Finset.univ \ used).Nonempty then some ((Finset.univ \ used).min' h)
          else some ⟨0, RWord.paletteSize_pos d (j + 1)⟩
        else none
    have hEq : greedyDistColor spec j C (k + 1) = stepMap ∘ F := by
      funext t
      simp only [Function.comp_apply, greedyDistColor, stepMap, F]
      cases greedyDistColor spec j C k t with
      | some c => rfl
      | none =>
        by_cases hk : C k t
        · simp only [hk, decide_true, ↓reduceIte]
          have hused : (Finset.univ.filter fun c : Fin (RWord.paletteSize d (j + 1)) =>
              ∃ w ∈ B, (t.1 w).1 = true ∧ greedyDistColor spec j C k (bareWalkEnd spec w.1 t) = some c) =
              (Finset.univ.filter fun c : Fin (RWord.paletteSize d (j + 1)) =>
                ∃ w : B, (t.1 w.1).1 = true ∧ greedyDistColor spec j C k (bareWalkEnd spec w.1.1 t) = some c) := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
            constructor <;> rintro ⟨a, h, hb, h1, h2⟩ <;> exact ⟨a, h, hb, h1, h2⟩
          dsimp only [P]
          rw [hused]
        · simp [hk]
    rw [hEq]
    exact hF_lc.comp stepMap

/-- Borel proper `(j + 1)`-distance color at the root of rigid trees (Appendix A.2). -/
theorem exists_borel_distMark_root [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)]
    (j : ℕ) :
    ∃ col : BareTree spec → Fin (RWord.paletteSize d (j + 1)),
      IsBorelMap col ∧
      ∀ (t : BareTree spec) (w : RWord spec.Col),
        spec.IsRigid t → (t.1 w).1 = true → w ≠ RWord.nil → w.1.length ≤ j + 1 →
        col (bareWalkEnd spec w.1 t) ≠ col t := by
  let P := RWord.paletteSize d (j + 1)
  let c0 : Fin P := ⟨0, RWord.paletteSize_pos d (j + 1)⟩
  let B : Finset (RWord spec.Col) := (RWord.ballFinset (Col := spec.Col) (j + 1)).erase RWord.nil
  let sep (n : ℕ) (t : BareTree spec) : Prop :=
    ∀ w ∈ B, (t.1 w).1 = true → spec.ballCode n (bareWalkEnd spec w.1 t) ≠ spec.ballCode n t
  have hsep_clopen : ∀ n, IsClopen {t : BareTree spec | sep n t} := fun n => by
    have hEq : {t : BareTree spec | sep n t} =
        ⋂ w ∈ B, ({t | (t.1 w).1 = false} ∪
          {t | spec.ballCode n (bareWalkEnd spec w.1 t) ≠ spec.ballCode n t}) := by
      ext t; simp only [Set.mem_ofPred_eq, sep, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h w hw; cases hb : (t.1 w).1
        · exact Or.inl rfl
        · exact Or.inr (h w hw hb)
      · intro h w hw ht
        rcases h w hw with hf | hne
        · rw [ht] at hf; cases hf
        · exact hne
    rw [hEq]
    have hfinite : ∀ w ∈ B, IsClopen ({t : BareTree spec | (t.1 w).1 = false} ∪
        {t | spec.ballCode n (bareWalkEnd spec w.1 t) ≠ spec.ballCode n t}) := fun w _ => by
      have hc1 : Continuous (fun t : BareTree spec => (t.1 w).1) :=
        continuous_fst.comp ((continuous_apply w).comp continuous_subtypeVal)
      have h1 : IsClopen {t : BareTree spec | (t.1 w).1 = false} :=
        ⟨isClosed_singleton.preimage hc1, (isOpen_discrete ({false} : Set Bool)).preimage hc1⟩
      have hc2 : Continuous (fun t : BareTree spec =>
          (spec.ballCode n (bareWalkEnd spec w.1 t), spec.ballCode n t)) :=
        ((spec.isLocallyConstant_ballCode n).continuous.comp (spec.continuous_bareWalkEnd w.1)).prodMk
          (spec.isLocallyConstant_ballCode n).continuous
      let Sneq : Set (spec.BallType n × spec.BallType n) := {p | p.1 ≠ p.2}
      have h2 : IsClopen {t : BareTree spec | spec.ballCode n (bareWalkEnd spec w.1 t) ≠ spec.ballCode n t} :=
        ⟨(isClosed_discrete Sneq).preimage hc2, (isOpen_discrete Sneq).preimage hc2⟩
      exact h1.union h2
    exact ⟨isClosed_biInter fun w hw => (hfinite w hw).isClosed,
           isOpen_biInter_finset fun w hw => (hfinite w hw).isOpen⟩
  have hsep_mono : ∀ {k n t}, k ≤ n → sep k t → sep n t := fun hkn hk w hw hpres heq =>
    hk w hw hpres (spec.ballCode_mono hkn heq)
  let hasSep (t : BareTree spec) : Prop := ∃ n, sep n t
  have hsep_exists : ∀ t, spec.IsRigid t → hasSep t := fun t hrig => by
    have h1 : ∀ w ∈ B, ∃ nw : ℕ, (t.1 w).1 = true →
        spec.ballCode nw (bareWalkEnd spec w.1 t) ≠ spec.ballCode nw t := fun w hw => by
      by_cases hp : (t.1 w).1 = true
      · have hwne : w ≠ RWord.nil := (Finset.mem_erase.mp hw).1
        have hne : bareWalkEnd spec w.1 t ≠ t := fun h => hwne (hrig w RWord.nil hp t.2.1 h)
        obtain ⟨nw, hnw⟩ := spec.exists_ballCode_ne hne
        exact ⟨nw, fun _ => hnw⟩
      · exact ⟨0, fun h => (hp h).elim⟩
    choose f hf using h1
    refine ⟨B.attach.sup (fun w => f w.1 w.2), fun w hw hp => ?_⟩
    have hle : f w hw ≤ B.attach.sup (fun u => f u.1 u.2) :=
      Finset.le_sup (f := fun u : {u // u ∈ B} => f u.1 u.2) (Finset.mem_attach B ⟨w, hw⟩)
    exact fun heq => hf w hw hp (spec.ballCode_mono hle heq)
  let firstSep (t : BareTree spec) : ℕ := if h : hasSep t then Nat.find h else 0
  have hfirstSep_spec : ∀ t, hasSep t → sep (firstSep t) t := fun t ht => by
    simp only [firstSep, dite_eq_left ht]; exact Nat.find_spec ht
  have hfirstSep_clopen : ∀ n, IsClopen {t : BareTree spec | hasSep t ∧ firstSep t = n} := fun n => by
    cases n with
    | zero =>
      have hEq : {t : BareTree spec | hasSep t ∧ firstSep t = 0} = {t | sep 0 t} := by
        ext t; simp only [Set.mem_ofPred_eq, firstSep]
        constructor
        · rintro ⟨ht, h0⟩; rw [dite_eq_left ht] at h0; rw [← h0]; exact Nat.find_spec ht
        · intro h0; refine ⟨⟨0, h0⟩, ?_⟩
          rw [dite_eq_left ⟨0, h0⟩]; exact Nat.eq_zero_of_le_zero (Nat.find_min' ⟨0, h0⟩ h0)
      rw [hEq]; exact hsep_clopen 0
    | succ k =>
      have hEq : {t : BareTree spec | hasSep t ∧ firstSep t = k + 1} =
          {t | sep (k + 1) t} ∩ {t | sep k t}ᶜ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, firstSep]
        constructor
        · rintro ⟨ht, hk⟩
          rw [dite_eq_left ht] at hk
          refine ⟨hk ▸ Nat.find_spec ht, fun hsk => ?_⟩
          have hle : Nat.find ht ≤ k := Nat.find_min' ht hsk
          omega
        · rintro ⟨hsk1, hnsk⟩
          have ht : hasSep t := ⟨k + 1, hsk1⟩
          refine ⟨ht, ?_⟩
          rw [dite_eq_left ht]
          have hle : Nat.find ht ≤ k + 1 := Nat.find_min' ht hsk1
          have hgt : k < Nat.find ht := by
            by_contra h
            exact hnsk (hsep_mono (Nat.le_of_not_lt h) (Nat.find_spec ht))
          omega
      rw [hEq]; exact (hsep_clopen (k + 1)).inter (hsep_clopen k).compl
  let : Encodable (Σ n : ℕ, spec.BallType n) := Encodable.ofCountable _
  let cls (t : BareTree spec) : ℕ :=
    Encodable.encode (⟨firstSep t, spec.ballCode (firstSep t) t⟩ : Σ n, spec.BallType n)
  let C (m : ℕ) (t : BareTree spec) : Prop := hasSep t ∧ cls t = m
  have hC_clopen : ∀ m : ℕ, IsClopen {t : BareTree spec | C m t} := fun m => by
    cases hdec : Encodable.decode₂ (Σ n : ℕ, spec.BallType n) m with
    | none =>
      have hEq : {t : BareTree spec | C m t} = ∅ := by
        ext t; simp only [C, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hm⟩
        have hsome := Encodable.decode₂_eq_some.mpr hm
        rw [hdec] at hsome; cases hsome
      rw [hEq]; exact isClopen_empty
    | some p =>
      rcases p with ⟨n, b⟩
      have hEq : {t : BareTree spec | C m t} =
          {t | hasSep t ∧ firstSep t = n} ∩ {t | spec.ballCode n t = b} := by
        ext t; simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨ht, hm⟩
          have h1 : (⟨firstSep t, spec.ballCode (firstSep t) t⟩ : Σ n, spec.BallType n) = ⟨n, b⟩ :=
            Encodable.encode_injective (hm.trans (Encodable.decode₂_eq_some.mp hdec).symm)
          cases h1
          exact ⟨⟨ht, rfl⟩, rfl⟩
        · rintro ⟨⟨ht, hn⟩, hb⟩
          refine ⟨ht, ?_⟩
          have h1 : (⟨firstSep t, spec.ballCode (firstSep t) t⟩ : Σ n, spec.BallType n) = ⟨n, b⟩ := by
            subst hn; rw [hb]
          dsimp only [cls]; rw [h1]
          exact Encodable.decode₂_eq_some.mp hdec
      rw [hEq]
      exact (hfirstSep_clopen n).inter ((spec.isLocallyConstant_ballCode n).isClopen_fiber b)
  let greedy := greedyDistColor spec j C
  have hgreedy_lc : ∀ m, IsLocallyConstant (greedy m) :=
    fun m => isLocallyConstant_greedyDistColor spec j C hC_clopen m
  have hgreedy_isSome : ∀ m t, (greedy m t).isSome = true ↔ hasSep t ∧ cls t < m := fun m => by
    induction m with
    | zero => intro t; simp [greedy, greedyDistColor]
    | succ k ih =>
      intro t
      change (greedyDistColor spec j C (k + 1) t).isSome = true ↔ _
      simp only [greedyDistColor]
      cases hp : greedyDistColor spec j C k t with
      | some c =>
        have hk := (ih t).mp (by simp [greedy, hp])
        simp [hk.1, Nat.lt_succ_of_lt hk.2]
      | none =>
        have hnot : ¬ (hasSep t ∧ cls t < k) := fun h => by
          have := (ih t).mpr h; simp [greedy, hp] at this
        by_cases heq : C k t
        · simp only [heq, ↓reduceIte]
          split_ifs <;> simp [heq.1, heq.2]
        · simp only [heq, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨ht, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact hnot ⟨ht, h1⟩
          · exact heq ⟨ht, h2⟩
  have hgreedy_stable : ∀ m t, hasSep t → cls t < m → greedy m t = greedy (cls t + 1) t := by
    intro m t ht hlt
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
      · have hsome := (hgreedy_isSome k t).mpr ⟨ht, h1⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
        have hstep : greedy (k + 1) t = greedy k t := by
          change greedyDistColor spec j C (k + 1) t = greedyDistColor spec j C k t
          simp [greedyDistColor, show greedyDistColor spec j C k t = some c from hc]
        rw [hstep, ih h1]
      · rw [h2]
  let col (t : BareTree spec) : Fin P :=
    if hasSep t then (greedy (cls t + 1) t).getD c0 else c0
  have hcol_some : ∀ t, hasSep t → greedy (cls t + 1) t = some (col t) := fun t ht => by
    have hsome := (hgreedy_isSome (cls t + 1) t).mpr ⟨ht, Nat.lt_succ_self _⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    simp only [col, ht, ↓reduceIte, hc, Option.getD_some]
  have hcol_borel : IsBorelMap col := by
    intro c
    have hhasSep_meas : MeasurableSet {t : BareTree spec | hasSep t} := by
      have hEq : {t : BareTree spec | hasSep t} = ⋃ n : ℕ, {t | sep n t} := by
        ext t; simp [hasSep]
      rw [hEq]; exact MeasurableSet.iUnion fun n => (hsep_clopen n).isOpen.measurableSet
    have hpos : MeasurableSet ({t | hasSep t} ∩ col ⁻¹' {c}) := by
      have hEq : {t | hasSep t} ∩ col ⁻¹' {c} =
          ⋃ m : ℕ, ({t | C m t} ∩ {t | (greedy (m + 1) t).getD c0 = c}) := by
        ext t; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_iUnion, col]
        constructor
        · rintro ⟨ht, hc⟩; simp only [ht, ↓reduceIte] at hc; exact ⟨cls t, ⟨ht, rfl⟩, hc⟩
        · rintro ⟨m, ⟨ht, hm⟩, hc⟩; exact ⟨ht, by simp [ht, hm, hc]⟩
      rw [hEq]
      refine MeasurableSet.iUnion fun m => (hC_clopen m).isOpen.measurableSet.inter ?_
      exact (((hgreedy_lc (m + 1)).comp (·.getD c0)).isClopen_fiber c).isOpen.measurableSet
    have hneg : MeasurableSet ({t | hasSep t}ᶜ ∩ col ⁻¹' {c}) := by
      by_cases hc : c0 = c
      · have hEq : {t | hasSep t}ᶜ ∩ col ⁻¹' {c} = {t | hasSep t}ᶜ := by
          ext t; by_cases ht : hasSep t <;> simp [col, ht, hc]
        rw [hEq]; exact hhasSep_meas.compl
      · have hEq : {t | hasSep t}ᶜ ∩ col ⁻¹' {c} = ∅ := by
          ext t; by_cases ht : hasSep t <;> simp [col, ht, hc]
        rw [hEq]; exact MeasurableSet.empty
    have hsplit : col ⁻¹' {c} = ({t | hasSep t} ∩ col ⁻¹' {c}) ∪ ({t | hasSep t}ᶜ ∩ col ⁻¹' {c}) := by
      ext t; by_cases ht : hasSep t <;> simp [ht]
    rw [hsplit]; exact hpos.union hneg
  have hpick_not_used : ∀ (t : BareTree spec) (ht : hasSep t),
      let k := cls t
      let used : Finset (Fin P) :=
        Finset.univ.filter fun c => ∃ w ∈ B, (t.1 w).1 = true ∧ greedy k (bareWalkEnd spec w.1 t) = some c
      col t ∉ used := by
    intro t ht
    set k := cls t
    set used : Finset (Fin P) :=
      Finset.univ.filter fun c => ∃ w ∈ B, (t.1 w).1 = true ∧ greedy k (bareWalkEnd spec w.1 t) = some c
    have hnone : greedy k t = none := by
      cases h : greedy k t with
      | none => rfl
      | some c =>
        have := (hgreedy_isSome k t).mp (by simp [h]); omega
    -- Show `used.card < P` via `card_present_ball_lt_palette`.
    obtain ⟨S, hS_mem, hS_card⟩ := spec.card_present_ball_lt_palette t RWord.nil t.2.1 (j + 1)
    let Bp := B.filter fun w => (t.1 w).1 = true
    have hBp_sub : Bp ⊆ S := fun w hw => by
      obtain ⟨hwB, hpres⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwne, hwball⟩ := Finset.mem_erase.mp hwB
      have hlen := spec.length_le_of_mem_ballFinset hwball
      have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hwne (Subtype.ext h))
      exact hS_mem w hpres (by rwa [RWord.dist_nil]) (by rwa [RWord.dist_nil])
    have hused_sub : used ⊆ Bp.image (fun w => (greedy k (bareWalkEnd spec w.1 t)).getD c0) := by
      intro c hc
      obtain ⟨_, w, hwB, hpres, hgc⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB, hpres⟩, by simp [hgc]⟩
    have hcard_lt : used.card < (Finset.univ : Finset (Fin P)).card := by
      calc used.card ≤ (Bp.image fun w => (greedy k (bareWalkEnd spec w.1 t)).getD c0).card :=
            Finset.card_le_card hused_sub
        _ ≤ Bp.card := Finset.card_image_le
        _ ≤ S.card := Finset.card_le_card hBp_sub
        _ < P := hS_card
        _ = (Finset.univ : Finset (Fin P)).card := by simp [P]
    have hne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      exact not_lt_of_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)) hcard_lt
    have hCk : C k t := ⟨ht, rfl⟩
    have hstep : greedy (k + 1) t = some ((Finset.univ \ used).min' hne) := by
      change greedyDistColor spec j C (k + 1) t = some ((Finset.univ \ used).min' hne)
      simp only [greedyDistColor, show greedyDistColor spec j C k t = none from hnone, hCk, ↓reduceIte]
      exact dite_eq_left hne
    have hval : col t = (Finset.univ \ used).min' hne := Option.some.inj ((hcol_some t ht).symm.trans hstep)
    rw [hval]
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
  refine ⟨col, hcol_borel, fun t w hrig hw hwne hwle => ?_⟩
  let t' := bareWalkEnd spec w.1 t
  have hrig' : spec.IsRigid t' := (spec.isRigid_bareWalkEnd_present hw).mpr hrig
  have ht : hasSep t := hsep_exists t hrig
  have ht' : hasSep t' := hsep_exists t' hrig'
  have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwne, RWord.mem_ballFinset hwle⟩
  have hcls_ne : cls t' ≠ cls t := by
    intro heq
    have hpair : (⟨firstSep t', spec.ballCode (firstSep t') t'⟩ : Σ n, spec.BallType n) =
        ⟨firstSep t, spec.ballCode (firstSep t) t⟩ := Encodable.encode_injective heq
    have hgen : ∀ {n₁ n₂ : ℕ}, (⟨n₁, spec.ballCode n₁ t'⟩ : Σ n, spec.BallType n) =
        ⟨n₂, spec.ballCode n₂ t⟩ → spec.ballCode n₂ t' = spec.ballCode n₂ t := by
      intro n₁ n₂ hp
      have h1 : n₁ = n₂ := congrArg Sigma.fst hp
      subst h1
      exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    have hb : spec.ballCode (firstSep t) t' = spec.ballCode (firstSep t) t := hgen hpair
    exact hfirstSep_spec t ht w hwB hw hb
  rcases lt_or_gt_of_ne hcls_ne with hlt | hgt
  · have hgc : greedy (cls t) t' = some (col t') :=
      (hgreedy_stable (cls t) t' ht' hlt).trans (hcol_some t' ht')
    intro heq
    apply hpick_not_used t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwB, hw, ?_⟩
    rw [← heq]; exact hgc
  · have hgc : greedy (cls t') t = some (col t) :=
      (hgreedy_stable (cls t') t ht hgt).trans (hcol_some t ht)
    let wRev : RWord spec.Col := ⟨w.1.reverse, RWord.reverse_isChain w.2⟩
    have hwRev_ne : wRev ≠ RWord.nil := fun h => hwne (Subtype.ext (by
      have := congrArg (fun u : RWord spec.Col => u.1.reverse) h
      simpa [wRev, RWord.nil] using this))
    have hwRev_B : wRev ∈ B := Finset.mem_erase.mpr ⟨hwRev_ne, RWord.mem_ballFinset (by simpa [wRev] using hwle)⟩
    have hwRev_pres : (t'.1 wRev).1 = true := by
      have hc := (spec.bareWalkEnd_present_coords t w hw).2 wRev
      rw [hc.1]
      have hnil : w.1.foldr RWord.step wRev = RWord.nil := by
        have h1 := foldr_step_reverse_cancel w.1 RWord.nil
        have h2 : w.1.reverse.foldr RWord.step RWord.nil = wRev := spec.foldr_step_nil wRev.1 wRev.2
        rwa [h2] at h1
      rw [hnil]; exact t.2.1
    intro heq
    apply hpick_not_used t' ht'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, wRev, hwRev_B, hwRev_pres, ?_⟩
    have hback : bareWalkEnd spec wRev.1 t' = t := spec.bareWalkEnd_reverse_invol w.1 t
    rw [hback, heq]; exact hgc

end FiniteEdge
end TreeSpec
end Paper3
