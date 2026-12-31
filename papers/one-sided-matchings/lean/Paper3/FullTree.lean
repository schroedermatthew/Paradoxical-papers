import Paper3.BareTreeExt
import Paper3.TreeShells

/-!
# Paper 3, §3.2: Full marked trees `FullTree` (free bits, distance marks, and Cantor space)

Defines `FullRaw`, `IsFullValid`, `FullTree spec` (countably many free bits and proper
`j`-distance markings for every `j ≥ 1`), proves greedy distance-marking extension
(`exists_fullTree_over_bareTree_extending`, `exists_fullTree_with_rootStar`), and proves
`isCantor_fullTree : IsCantor (FullTree spec)`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

private theorem clopen_basis_of_compact_t2_td (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U} :=
  isTopologicalBasis_isClopen


private theorem subtype_totallyDisconnected {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    (P : X → Prop) : TotallyDisconnectedSpace {x : X // P x} := by
  constructor
  intro s _ hs a ha b hb
  have himg : IsPreconnected (Subtype.val '' s) := hs.image Subtype.val continuous_subtypeVal.continuousOn
  have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ (Subtype.val '' s) (Set.subset_univ _) himg
  exact Subtype.ext (hsub (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))


/-! ### `FullTree spec` (§3.2: free bits `ℕ → Bool` and proper `j`-distance markings) -/

/-- Ambient coordinate space for `FullTree spec`: a bare tree raw coordinate, countably many
free bits `ℕ → Bool`, and proper `(j + 1)`-distance marks at every reduced word. -/
abbrev FullRaw (spec : TreeSpec d) :=
  BareRaw spec × (RWord spec.Col → ℕ → Bool) ×
    (RWord spec.Col → (j : ℕ) → Fin (RWord.paletteSize d (j + 1)))

/-- Validity predicate for `FullTree spec`: valid bare tree, bit 0 agrees with bare bit,
dummy values off present vertices, and proper `(j + 1)`-distance markings (§3.2). -/
def IsFullValid (x : FullRaw spec) : Prop :=
  spec.IsBareValid x.1 ∧
  (∀ w : RWord spec.Col, x.2.1 w 0 = (x.1 w).2.2.2) ∧
  (∀ w : RWord spec.Col, (x.1 w).1 = false →
    (∀ n, x.2.1 w n = false) ∧ (∀ j, x.2.2 w j = ⟨0, RWord.paletteSize_pos d (j + 1)⟩)) ∧
  (∀ (u v : RWord spec.Col) (j : ℕ),
    (x.1 u).1 = true → (x.1 v).1 = true →
    0 < RWord.dist u v → RWord.dist u v ≤ j + 1 →
    x.2.2 u j ≠ x.2.2 v j)

/-- **§3.2**: Full marked rooted tree space for `spec : TreeSpec d`. -/
abbrev FullTree (spec : TreeSpec d) := {x : FullRaw spec // spec.IsFullValid x}

theorem isClosed_isFullValid : IsClosed {x : FullRaw spec | spec.IsFullValid x} := by
  have h1 : IsClosed {x : FullRaw spec | spec.IsBareValid x.1} :=
    spec.isClosed_isBareValid.preimage continuous_fst
  have hc_pres (w : RWord spec.Col) : Continuous (fun x : FullRaw spec => (x.1 w).1) :=
    continuous_fst.comp ((continuous_apply w).comp continuous_fst)
  have hc_bit0 (w : RWord spec.Col) : Continuous (fun x : FullRaw spec => (x.1 w).2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp ((continuous_apply w).comp continuous_fst)
  have hc_bits (w : RWord spec.Col) (n : ℕ) : Continuous (fun x : FullRaw spec => x.2.1 w n) :=
    (continuous_apply n).comp ((continuous_apply w).comp (continuous_fst.comp continuous_snd))
  have hc_dm (w : RWord spec.Col) (j : ℕ) : Continuous (fun x : FullRaw spec => x.2.2 w j) :=
    (continuous_apply j).comp ((continuous_apply w).comp (continuous_snd.comp continuous_snd))
  have h2 : IsClosed {x : FullRaw spec | ∀ w, x.2.1 w 0 = (x.1 w).2.2.2} := by
    have hEq : {x : FullRaw spec | ∀ w, x.2.1 w 0 = (x.1 w).2.2.2} =
        ⋂ w, {x : FullRaw spec | x.2.1 w 0 = (x.1 w).2.2.2} := by ext x; simp
    rw [hEq]
    exact isClosed_iInter fun w => isClosed_eq (hc_bits w 0) (hc_bit0 w)
  have h3 : IsClosed {x : FullRaw spec | ∀ w, (x.1 w).1 = false →
      (∀ n, x.2.1 w n = false) ∧ (∀ j, x.2.2 w j = ⟨0, RWord.paletteSize_pos d (j + 1)⟩)} := by
    have hEq : {x : FullRaw spec | ∀ w, (x.1 w).1 = false →
        (∀ n, x.2.1 w n = false) ∧ (∀ j, x.2.2 w j = ⟨0, RWord.paletteSize_pos d (j + 1)⟩)} =
        ⋂ w, ({x | (x.1 w).1 = true} ∪
          ((⋂ n, {x | x.2.1 w n = false}) ∩
           (⋂ j, {x | x.2.2 w j = ⟨0, RWord.paletteSize_pos d (j + 1)⟩}))) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro h w; cases hb : (x.1 w).1
        · exact Or.inr (h w hb)
        · exact Or.inl rfl
      · intro h w hf
        rcases h w with ht | hok
        · rw [hf] at ht; cases ht
        · exact hok
    rw [hEq]
    exact isClosed_iInter fun w =>
      (isClosed_eq (hc_pres w) continuous_const).union
        ((isClosed_iInter fun n => isClosed_eq (hc_bits w n) continuous_const).inter
         (isClosed_iInter fun j => isClosed_eq (hc_dm w j) continuous_const))
  have h4 : IsClosed {x : FullRaw spec | ∀ (u v : RWord spec.Col) (j : ℕ),
      (x.1 u).1 = true → (x.1 v).1 = true →
      0 < RWord.dist u v → RWord.dist u v ≤ j + 1 →
      x.2.2 u j ≠ x.2.2 v j} := by
    have hEq : {x : FullRaw spec | ∀ (u v : RWord spec.Col) (j : ℕ),
        (x.1 u).1 = true → (x.1 v).1 = true →
        0 < RWord.dist u v → RWord.dist u v ≤ j + 1 →
        x.2.2 u j ≠ x.2.2 v j} =
        ⋂ (u : RWord spec.Col) (v : RWord spec.Col) (j : ℕ)
          (_ : 0 < RWord.dist u v) (_ : RWord.dist u v ≤ j + 1),
          ({x | (x.1 u).1 = false} ∪ {x | (x.1 v).1 = false} ∪ {x | x.2.2 u j ≠ x.2.2 v j}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro h u v j hpos hle
        cases hu : (x.1 u).1
        · exact Or.inl (Or.inl rfl)
        · cases hv : (x.1 v).1
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (h u v j hu hv hpos hle)
      · intro h u v j hu hv hpos hle
        rcases h u v j hpos hle with (hf | hf) | hne
        · rw [hu] at hf; cases hf
        · rw [hv] at hf; cases hf
        · exact hne
    rw [hEq]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    refine ((isClosed_eq (hc_pres u) continuous_const).union
      (isClosed_eq (hc_pres v) continuous_const)).union ?_
    have hneq : IsClosed {x : FullRaw spec | x.2.2 u j ≠ x.2.2 v j} := by
      have : {x : FullRaw spec | x.2.2 u j ≠ x.2.2 v j} =
          (fun x : FullRaw spec => (x.2.2 u j, x.2.2 v j)) ⁻¹' {p | p.1 ≠ p.2} := rfl
      rw [this]
      exact (isClosed_discrete _).preimage ((hc_dm u j).prodMk (hc_dm v j))
    exact hneq
  exact h1.inter (h2.inter (h3.inter h4))

instance instCompactFullTree : CompactSpace (FullTree spec) :=
  isCompact_iff_compactSpace.mp (spec.isClosed_isFullValid.isCompact)

instance instSecondCountableFullTree : SecondCountableTopology (FullTree spec) :=
  subtype_secondCountable spec.IsFullValid

instance instTotallyDisconnectedFullTree : TotallyDisconnectedSpace (FullTree spec) := by
  have : TotallyDisconnectedSpace (BareRaw spec) := inferInstance
  have : TotallyDisconnectedSpace (RWord spec.Col → ℕ → Bool) := inferInstance
  have : TotallyDisconnectedSpace (RWord spec.Col → (j : ℕ) → Fin (RWord.paletteSize d (j + 1))) := inferInstance
  have : TotallyDisconnectedSpace (FullRaw spec) := Prod.totallyDisconnectedSpace
  exact subtype_totallyDisconnected spec.IsFullValid

instance instMetrizableFullTree : TopologicalSpace.MetrizableSpace (FullTree spec) :=
  metrizable_of_compact_t2_sc (FullTree spec)

/-- Forget extra free bits and distance marks (`FullTree spec → BareTree spec`). -/
def forget : FullTree spec → BareTree spec := fun x => ⟨x.1.1, x.2.1⟩

theorem continuous_forget : Continuous (spec.forget) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _


/-- **§3.2 & §3.3 & §6.2**: Extend any proper distance marking `dm0` on a finite set `F` of
vertices of `x : BareTree spec` (plus arbitrary free bits `bits` agreeing on bit 0) to a full
valid `FullTree spec` over `x`! -/
theorem exists_fullTree_over_bareTree_extending (x : BareTree spec)
    (F : Finset (RWord spec.Col))
    (bits : RWord spec.Col → ℕ → Bool)
    (hbit0 : ∀ w, (x.1 w).1 = true → bits w 0 = (x.1 w).2.2.2)
    (dm0 : (j : ℕ) → RWord spec.Col → Fin (RWord.paletteSize d (j + 1)))
    (hdm0 : ∀ (j : ℕ) (u v : RWord spec.Col), u ∈ F → v ∈ F →
      (x.1 u).1 = true → (x.1 v).1 = true →
      0 < RWord.dist u v → RWord.dist u v ≤ j + 1 → dm0 j u ≠ dm0 j v) :
    ∃ y : FullTree spec, spec.forget y = x ∧
      (∀ w, (x.1 w).1 = true → y.1.2.1 w = bits w) ∧
      (∀ w ∈ F, (x.1 w).1 = true → ∀ j, y.1.2.2 w j = dm0 j w) := by
  have hcol : ∀ j : ℕ, ∃ f : RWord spec.Col → Fin (RWord.paletteSize d (j + 1)),
      (∀ w, (x.1 w).1 = false → f w = ⟨0, RWord.paletteSize_pos d (j + 1)⟩) ∧
      (∀ w ∈ F, (x.1 w).1 = true → f w = dm0 j w) ∧
      (∀ u v, (x.1 u).1 = true → (x.1 v).1 = true →
        0 < RWord.dist u v → RWord.dist u v ≤ j + 1 → f u ≠ f v) := by
    intro j
    let : Encodable (RWord spec.Col) := Encodable.ofCountable (RWord spec.Col)
    let stepFn (n : ℕ) (prev : ∀ m < n, Fin (RWord.paletteSize d (j + 1))) :
        Fin (RWord.paletteSize d (j + 1)) :=
      match Encodable.decode (α := RWord spec.Col) n with
      | none => ⟨0, RWord.paletteSize_pos d (j + 1)⟩
      | some u =>
        if hu : (x.1 u).1 = true then
          if u ∈ F then dm0 j u
          else
            let S := Classical.choose (spec.card_present_ball_lt_palette x u hu (j + 1))
            let SF := S.filter fun v => v ∈ F
            let Sprev := S.filter fun v => v ∉ F ∧ Encodable.encode v < n
            let usedF : Finset (Fin (RWord.paletteSize d (j + 1))) := SF.image (dm0 j)
            let usedP : Finset (Fin (RWord.paletteSize d (j + 1))) :=
              Sprev.attach.image fun v =>
                prev (Encodable.encode v.1) (Finset.mem_filter.mp (show v.1 ∈ S.filter _ from v.2)).2.2
            let used := usedF ∪ usedP
            have hlt : used.card < (Finset.univ : Finset (Fin (RWord.paletteSize d (j + 1)))).card := by
              have hdisj : Disjoint SF Sprev := by
                rw [Finset.disjoint_left]
                intro v hv1 hv2
                exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp hv1).2
              have hsub : SF ∪ Sprev ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              have h1 : usedF.card ≤ SF.card := Finset.card_image_le
              have h2 : usedP.card ≤ Sprev.card := by
                have := Finset.card_image_le (s := Sprev.attach)
                  (f := fun v => prev (Encodable.encode v.1)
                    (Finset.mem_filter.mp (show v.1 ∈ S.filter _ from v.2)).2.2)
                rwa [Finset.card_attach] at this
              have h3 : used.card ≤ S.card := by
                calc used.card ≤ usedF.card + usedP.card := Finset.card_union_le _ _
                  _ ≤ SF.card + Sprev.card := Nat.add_le_add h1 h2
                  _ = (SF ∪ Sprev).card := (Finset.card_union_of_disjoint hdisj).symm
                  _ ≤ S.card := Finset.card_le_card hsub
              have h4 : S.card < RWord.paletteSize d (j + 1) :=
                (Classical.choose_spec (spec.card_present_ball_lt_palette x u hu (j + 1))).2
              simpa using lt_of_le_of_lt h3 h4
            have hne : (Finset.univ \ used).Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]
              intro h
              have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp h
              exact not_lt_of_ge (Finset.card_le_card hsub) hlt
            Classical.choose hne
        else ⟨0, RWord.paletteSize_pos d (j + 1)⟩
    let greedy : ℕ → Fin (RWord.paletteSize d (j + 1)) := Nat.lt_wfRel.wf.fix stepFn
    have hgreedy_eq : ∀ n, greedy n = stepFn n (fun m _ => greedy m) :=
      fun n => WellFounded.fix_eq _ _ _
    let f (u : RWord spec.Col) : Fin (RWord.paletteSize d (j + 1)) := greedy (Encodable.encode u)
    have hf_F : ∀ w ∈ F, (x.1 w).1 = true → f w = dm0 j w := fun w hwF hw => by
      have hEq : f w = stepFn (Encodable.encode w) (fun m _ => greedy m) := hgreedy_eq _
      rw [hEq]; simp [stepFn, Encodable.encodek, hw, hwF]
    have hf_not_used : ∀ u (hu : (x.1 u).1 = true), u ∉ F →
        let S := Classical.choose (spec.card_present_ball_lt_palette x u hu (j + 1))
        let SF := S.filter fun v => v ∈ F
        let Sprev := S.filter fun v => v ∉ F ∧ Encodable.encode v < Encodable.encode u
        f u ∉ SF.image (dm0 j) ∪ Sprev.attach.image (fun v => greedy (Encodable.encode v.1)) := by
      intro u hu huF
      set S := Classical.choose (spec.card_present_ball_lt_palette x u hu (j + 1))
      have hspec := Classical.choose_spec (spec.card_present_ball_lt_palette x u hu (j + 1))
      set SF := S.filter fun v => v ∈ F
      set Sprev := S.filter fun v => v ∉ F ∧ Encodable.encode v < Encodable.encode u
      have hEq : f u = stepFn (Encodable.encode u) (fun m _ => greedy m) := hgreedy_eq _
      rw [hEq]
      simp only [stepFn, Encodable.encodek, dite_eq_left hu, huF, ↓reduceIte]
      have hne' : (Finset.univ \
          (SF.image (dm0 j) ∪ Sprev.attach.image (fun v => greedy (Encodable.encode v.1)))).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro h
        have hsub : Finset.univ ⊆
            SF.image (dm0 j) ∪ Sprev.attach.image (fun v => greedy (Encodable.encode v.1)) :=
          Finset.sdiff_eq_empty_iff_subset.mp h
        have hdisj : Disjoint SF Sprev := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp hv1).2
        have hsubS : SF ∪ Sprev ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have h1 : (SF.image (dm0 j)).card ≤ SF.card := Finset.card_image_le
        have h2 : (Sprev.attach.image (fun v => greedy (Encodable.encode v.1))).card ≤ Sprev.card := by
          have := Finset.card_image_le (s := Sprev.attach) (f := fun v => greedy (Encodable.encode v.1))
          rwa [Finset.card_attach] at this
        have h3 : (SF.image (dm0 j) ∪ Sprev.attach.image (fun v => greedy (Encodable.encode v.1))).card ≤ S.card := by
          calc _ ≤ (SF.image (dm0 j)).card + (Sprev.attach.image (fun v => greedy (Encodable.encode v.1))).card :=
                Finset.card_union_le _ _
            _ ≤ SF.card + Sprev.card := Nat.add_le_add h1 h2
            _ = (SF ∪ Sprev).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ S.card := Finset.card_le_card hsubS
        have hlt' : (SF.image (dm0 j) ∪ Sprev.attach.image (fun v => greedy (Encodable.encode v.1))).card <
            (Finset.univ : Finset (Fin (RWord.paletteSize d (j + 1)))).card := by
          simpa using lt_of_le_of_lt h3 hspec.2
        exact not_lt_of_ge (Finset.card_le_card hsub) hlt'
      exact (Finset.mem_sdiff.mp (Classical.choose_spec hne')).2
    refine ⟨f, ?_, hf_F, ?_⟩
    · intro w hw
      have hEq : f w = stepFn (Encodable.encode w) (fun m _ => greedy m) := hgreedy_eq _
      rw [hEq]; simp [stepFn, Encodable.encodek, hw]
    · intro u v hu hv hpos hle
      by_cases huF : u ∈ F <;> by_cases hvF : v ∈ F
      · rw [hf_F u huF hu, hf_F v hvF hv]
        exact hdm0 j u v huF hvF hu hv hpos hle
      · -- `u ∈ F`, `v ∉ F`
        have hspec := Classical.choose_spec (spec.card_present_ball_lt_palette x v hv (j + 1))
        have huS : u ∈ Classical.choose (spec.card_present_ball_lt_palette x v hv (j + 1)) :=
          hspec.1 u hu (by rwa [RWord.dist_symm]) (by rwa [RWord.dist_symm])
        have hnot := hf_not_used v hv hvF
        intro heq
        rw [hf_F u huF hu] at heq
        apply hnot
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, huF⟩, heq⟩)
      · -- `u ∉ F`, `v ∈ F`
        have hspec := Classical.choose_spec (spec.card_present_ball_lt_palette x u hu (j + 1))
        have hvS : v ∈ Classical.choose (spec.card_present_ball_lt_palette x u hu (j + 1)) :=
          hspec.1 v hv hpos hle
        have hnot := hf_not_used u hu huF
        intro heq
        rw [hf_F v hvF hv] at heq
        apply hnot
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvF⟩, heq.symm⟩)
      · -- `u ∉ F`, `v ∉ F`
        have hne : u ≠ v := fun h => by rw [h, RWord.dist_self] at hpos; omega
        have hne_enc : Encodable.encode u ≠ Encodable.encode v := fun h => hne (Encodable.encode_injective h)
        rcases lt_or_gt_of_ne hne_enc with hlt | hgt
        · have hspec := Classical.choose_spec (spec.card_present_ball_lt_palette x v hv (j + 1))
          have huS : u ∈ Classical.choose (spec.card_present_ball_lt_palette x v hv (j + 1)) :=
            hspec.1 u hu (by rwa [RWord.dist_symm]) (by rwa [RWord.dist_symm])
          have hnot := hf_not_used v hv hvF
          intro heq
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr ⟨huS, huF, hlt⟩⟩,
            Finset.mem_attach _ _, heq⟩)
        · have hspec := Classical.choose_spec (spec.card_present_ball_lt_palette x u hu (j + 1))
          have hvS : v ∈ Classical.choose (spec.card_present_ball_lt_palette x u hu (j + 1)) :=
            hspec.1 v hv hpos hle
          have hnot := hf_not_used u hu huF
          intro heq
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, Finset.mem_filter.mpr ⟨hvS, hvF, hgt⟩⟩,
            Finset.mem_attach _ _, heq.symm⟩)
  choose dm hdm_off hdm_F hdm_prop using hcol
  let bits' (w : RWord spec.Col) (n : ℕ) : Bool := if (x.1 w).1 = true then bits w n else false
  let raw : FullRaw spec := (x.1, bits', fun w j => dm j w)
  have hvalid : spec.IsFullValid raw := by
    refine ⟨x.2, fun w => ?_, fun w hw => ?_, fun u v j hu hv hpos hle => hdm_prop j u v hu hv hpos hle⟩
    · simp only [raw, bits']
      cases h : (x.1 w).1
      · simp [x.2.2.2.2.1 w h]
      · simp [hbit0 w h]
    · change (x.1 w).1 = false at hw
      exact ⟨fun n => by simp [raw, bits', hw], fun j => hdm_off j w hw⟩
  refine ⟨⟨raw, hvalid⟩, Subtype.ext rfl, fun w hw => ?_, fun w hwF hw j => hdm_F j w hwF hw⟩
  funext n; simp [raw, bits', hw]

/-- **§3.2**: Every valid `BareTree spec` admits a proper `(j + 1)`-distance marking for every `j`
(and arbitrary extra bits `ℕ → Bool` agreeing on bit 0). -/
theorem exists_fullTree_over_bareTree (x : BareTree spec) (bits : RWord spec.Col → ℕ → Bool)
    (hbit0 : ∀ w, (x.1 w).1 = true → bits w 0 = (x.1 w).2.2.2) :
    ∃ y : FullTree spec, spec.forget y = x ∧
      ∀ w, (x.1 w).1 = true → y.1.2.1 w = bits w := by
  obtain ⟨y, hfg, hbits, _⟩ := spec.exists_fullTree_over_bareTree_extending x ∅ bits hbit0
    (fun j _ => ⟨0, RWord.paletteSize_pos d (j + 1)⟩) (fun _ _ _ h => by simp at h)
  exact ⟨y, hfg, hbits⟩

/-- Every allowed star occurs at the root of a `FullTree spec` (§3.2). -/
theorem exists_fullTree_with_rootStar (s₀ : spec.StarData) (hs₀ : s₀ ∈ spec.allowedStar) :
    ∃ x : FullTree spec, spec.bareStarAt x.1.1 RWord.nil = s₀ := by
  obtain ⟨bx, hstar, _⟩ := spec.exists_bareTree_with_rootStar s₀ hs₀ (fun _ => false)
  obtain ⟨fx, hfg, _⟩ := spec.exists_fullTree_over_bareTree bx
    (fun w n => if n = 0 then (bx.1 w).2.2.2 else false) (fun _ _ => rfl)
  refine ⟨fx, ?_⟩
  have heq : fx.1.1 = bx.1 := congrArg Subtype.val hfg
  rw [heq]; exact hstar

/-- `FullTree spec` is a Cantor space (§3.2): nonempty, compact, metrizable, clopen basis,
and no isolated points (via flipping free bits at the root). -/
theorem isCantor_fullTree : IsCantor (FullTree spec) := by
  obtain ⟨s₀, hs₀⟩ := spec.nonempty_allowedStar
  obtain ⟨x₀, _⟩ := spec.exists_fullTree_with_rootStar s₀ hs₀
  refine ⟨⟨x₀⟩, inferInstance, inferInstance, ?_, ?_⟩
  · -- Clopen basis: compact T2 totally disconnected space has a clopen topological basis.
    exact clopen_basis_of_compact_t2_td (FullTree spec)
  · -- No isolated points: flip a high-index free bit `n ≥ 1` at the root inside any open neighborhood!
    intro x hopen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUopen, hUeq⟩ := hopen
    have hxU : x.1 ∈ U := by
      have : x ∈ Subtype.val ⁻¹' U := by rw [hUeq]; exact Set.mem_singleton x
      exact this
    let flip (n : ℕ) : FullRaw spec :=
      (x.1.1,
       fun w m => if w = RWord.nil ∧ m = n + 1 then !x.1.2.1 w m else x.1.2.1 w m,
       x.1.2.2)
    have hflip_valid : ∀ n, spec.IsFullValid (flip n) := fun n => by
      refine ⟨x.2.1, fun w => ?_, fun w hw => ?_, x.2.2.2.2⟩
      · simp [flip, x.2.2.1 w]
      · have hne : w ≠ RWord.nil := fun h => by rw [h, x.2.1.1] at hw; cases hw
        exact ⟨fun m => by simp [flip, hne, (x.2.2.2.1 w hw).1 m], (x.2.2.2.1 w hw).2⟩
    have hflip_ne : ∀ n, (⟨flip n, hflip_valid n⟩ : FullTree spec) ≠ x := fun n h => by
      have h1 := congrFun (congrFun (congrArg (fun z : FullTree spec => z.1.2.1) h) RWord.nil) (n + 1)
      simp only [flip, true_and, ↓reduceIte] at h1
      cases hb : x.1.2.1 RWord.nil (n + 1) <;> simp [hb] at h1
    have htend : Tendsto flip atTop (nhds x.1) := by
      rw [nhds_prod_eq]
      refine tendsto_const_nhds.prodMk ?_
      rw [nhds_prod_eq]
      refine (tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr fun m => ?_).prodMk tendsto_const_nhds
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => ?_
      have hne : m ≠ n + 1 := by omega
      simp [hne]
    obtain ⟨n, hn⟩ := (htend.eventually (hUopen.mem_nhds hxU)).exists
    have hmem : (⟨flip n, hflip_valid n⟩ : FullTree spec) ∈ Subtype.val ⁻¹' U := hn
    rw [hUeq, Set.mem_singleton_iff] at hmem
    exact hflip_ne n hmem


end TreeSpec
end Paper3
