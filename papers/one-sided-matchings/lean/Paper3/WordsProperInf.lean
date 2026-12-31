import Paper3.WordsTagged

/-!
# Paper 3, §8.4: Proper-infiniteness cancellation and minimal-graph word embeddings
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Words

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly Theorem1

section WordEquiv

variable {V I : Type*} [TopologicalSpace V]

/-- **§8.4 Cancellation trick**: If `A + T ≃ B + T`, `A + T ⪯ A`, and `B + T ⪯ B`, then `A ≃ B`! -/
theorem taggedEquiv_cancel (G : ColorGraph V I) {A B T : TaggedClopen V}
    (hAB : TaggedEquiv G (A.add T) (B.add T))
    (hA : TaggedEmbed G (A.add T) A) (hB : TaggedEmbed G (B.add T) B) :
    Nonempty (TaggedEquiv G A B) := by
  obtain ⟨D, ⟨hAD⟩⟩ := hA
  obtain ⟨E, ⟨hBE⟩⟩ := hB
  -- `A ≃ (A + T) + D ≃ (B + T) + D` and `B ≃ (B + T) + E ≃ (A + T) + E`!
  let eA_BTD : TaggedEquiv G A ((B.add T).add D) :=
    hAD.symm.trans (hAB.sumCongr (TaggedEquiv.refl G D))
  let eB_ATE : TaggedEquiv G B ((A.add T).add E) :=
    hBE.symm.trans (hAB.symm.sumCongr (TaggedEquiv.refl G E))
  -- Substitute `B ≃ (A + T) + E` into `A ≃ (B + T) + D`, swap `E` and `D`, collapse `(A + T) + D ≃ A`!
  let step1 : TaggedEquiv G A ((((A.add T).add E).add T).add D) :=
    eA_BTD.trans ((eB_ATE.sumCongr (TaggedEquiv.refl G T)).sumCongr (TaggedEquiv.refl G D))
  -- Regroup `(((A + T) + E) + T) + D ≃ (((A + T) + D) + T) + E`!
  let swapED : TaggedEquiv G ((((A.add T).add E).add T).add D) ((((A.add T).add D).add T).add E) :=
    ((TaggedEquiv.addAssoc G (A.add T) E T).sumCongr (TaggedEquiv.refl G D)).trans
      ((TaggedEquiv.addAssoc G (A.add T) (E.add T) D).trans
        (((TaggedEquiv.refl G (A.add T)).sumCongr
          (((TaggedEquiv.addComm G E T).sumCongr (TaggedEquiv.refl G D)).trans
            ((TaggedEquiv.addAssoc G T E D).trans
              ((TaggedEquiv.refl G T).sumCongr (TaggedEquiv.addComm G E D))) |>.trans
            (TaggedEquiv.addAssoc G T D E).symm |>.trans
            ((TaggedEquiv.addComm G T D).sumCongr (TaggedEquiv.refl G E)))).trans
          ((TaggedEquiv.addAssoc G (A.add T) (D.add T) E).symm.trans
            ((TaggedEquiv.addAssoc G (A.add T) D T).symm.sumCongr (TaggedEquiv.refl G E)))))
  let step3 : TaggedEquiv G ((((A.add T).add D).add T).add E) ((A.add T).add E) :=
    ((hAD.sumCongr (TaggedEquiv.refl G T)).sumCongr (TaggedEquiv.refl G E))
  exact ⟨step1.trans (swapED.trans (step3.trans eB_ATE.symm))⟩

/-- Embedding `A ⪯ B` is transitive and preserved by `+`! -/
theorem taggedEmbed_trans {G : ColorGraph V I} {A B C : TaggedClopen V}
    (h1 : TaggedEmbed G A B) (h2 : TaggedEmbed G B C) : TaggedEmbed G A C := by
  obtain ⟨D1, ⟨e1⟩⟩ := h1
  obtain ⟨D2, ⟨e2⟩⟩ := h2
  exact ⟨D1.add D2, ⟨(TaggedEquiv.addAssoc G A D1 D2).symm.trans
    ((e1.sumCongr (TaggedEquiv.refl G D2)).trans e2)⟩⟩

theorem taggedEmbed_of_equiv {G : ColorGraph V I} {A B : TaggedClopen V}
    (e : TaggedEquiv G A B) : TaggedEmbed G A B := by
  let Emp : TaggedClopen V := ⟨Empty, fun x => x.elim, fun x => x.elim⟩
  exact ⟨Emp, ⟨(TaggedEquiv.reindex G (Equiv.sumEmpty A.Idx Empty) (fun x => by cases x; rfl; exact ‹Empty›.elim)).trans e⟩⟩

theorem taggedEmbed_sumCongr {G : ColorGraph V I} {A₁ B₁ A₂ B₂ : TaggedClopen V}
    (h1 : TaggedEmbed G A₁ B₁) (h2 : TaggedEmbed G A₂ B₂) : TaggedEmbed G (A₁.add A₂) (B₁.add B₂) := by
  obtain ⟨D1, ⟨e1⟩⟩ := h1
  obtain ⟨D2, ⟨e2⟩⟩ := h2
  let rearr : TaggedEquiv G ((A₁.add A₂).add (D1.add D2)) ((A₁.add D1).add (A₂.add D2)) :=
    (TaggedEquiv.addAssoc G A₁ A₂ (D1.add D2)).trans
      (((TaggedEquiv.refl G A₁).sumCongr
        ((TaggedEquiv.addAssoc G A₂ D1 D2).symm.trans
          (((TaggedEquiv.addComm G A₂ D1).sumCongr (TaggedEquiv.refl G D2)).trans
            (TaggedEquiv.addAssoc G D1 A₂ D2)))).trans
        (TaggedEquiv.addAssoc G A₁ D1 (A₂.add D2)).symm)
  exact ⟨D1.add D2, ⟨rearr.trans (e1.sumCongr e2)⟩⟩

/-- Proper infiniteness iteration: if `A + A ⪯ A`, then `n * A ⪯ A` (for `n ≥ 1`, via `copies` or iterated add)! -/
theorem taggedEmbed_copies_of_properInf {G : ColorGraph V I} {U : Set V} (hU : IsClopen U)
    (hpi : TaggedEmbed G ((TaggedClopen.single U hU).add (TaggedClopen.single U hU)) (TaggedClopen.single U hU)) :
    ∀ n : ℕ, TaggedEmbed G (TaggedClopen.copies n U hU) (TaggedClopen.single U hU) := by
  intro n
  induction n with
  | zero =>
    exact ⟨TaggedClopen.single U hU, ⟨TaggedEquiv.reindex G (Equiv.emptySum (Fin 0) Unit)
      (fun x => by cases x with | inl h => exact Fin.elim0 h | inr u => cases u; rfl)⟩⟩
  | succ n ih =>
    let fin1Unit : Fin 1 ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨0, by omega⟩,
        left_inv := fun i => Fin.ext (by omega), right_inv := fun u => by cases u; rfl }
    have hsplit : TaggedEquiv G (TaggedClopen.copies (n + 1) U hU)
        ((TaggedClopen.copies n U hU).add (TaggedClopen.single U hU)) :=
      (TaggedEquiv.copiesAdd G n 1 U hU).symm.trans
        ((TaggedEquiv.refl G _).sumCongr (TaggedEquiv.reindex G fin1Unit (fun _ => rfl)))
    exact taggedEmbed_trans (taggedEmbed_of_equiv hsplit)
      (taggedEmbed_trans (taggedEmbed_sumCongr ih (taggedEmbed_of_equiv (TaggedEquiv.refl G _))) hpi)

/-- Convert a `TaggedEquiv` between `copies k V₀` and `copies k V₁` to a `ClopenWordBijection G k`! -/
def clopenWordBijectionOfTaggedEquiv {G : ColorGraph V I} {k : ℕ}
    (e : TaggedEquiv G (TaggedClopen.copies k (G.sideSet false) (G.isClopen_sideSet false))
      (TaggedClopen.copies k (G.sideSet true) (G.isClopen_sideSet true))) :
    ClopenWordBijection G k :=
  let mkPt : G.sideSet false × Fin k → (TaggedClopen.copies k (G.sideSet false) (G.isClopen_sideSet false)).Pt :=
    fun p => ⟨p.2, p.1⟩
  { word := fun p => e.word (mkPt p)
    copy := fun p => e.tgtIdx (mkPt p)
    word_lc := by
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨x, r⟩
      have hev := (IsLocallyConstant.iff_eventually_eq _).mp (e.word_lc r) x
      rw [nhds_prod_eq]
      filter_upwards [hev.prod_mk (isOpen_discrete ({r} : Set (Fin k)) |>.mem_nhds rfl)] with ⟨y, r'⟩ ⟨hy, hr'⟩
      have hrEq : r' = r := hr'; subst hrEq; exact hy
    copy_lc := by
      let f : G.sideSet false × Fin k → Fin k := fun p => e.tgtIdx (mkPt p)
      change IsLocallyConstant f
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨x, r⟩
      have hev := (IsLocallyConstant.iff_eventually_eq _).mp (e.tgtIdx_lc r) x
      rw [nhds_prod_eq]
      filter_upwards [hev.prod_mk (isOpen_discrete ({r} : Set (Fin k)) |>.mem_nhds rfl)] with ⟨y, r'⟩ ⟨hy, hr'⟩
      have hrEq : r' = r := hr'; subst hrEq; exact hy
    valid := fun p => e.valid (mkPt p)
    side_end := fun p => e.mem_tgt (mkPt p)
    bij := by
      let sw0 : G.sideSet false × Fin k ≃ (TaggedClopen.copies k (G.sideSet false) (G.isClopen_sideSet false)).Pt :=
        { toFun := mkPt, invFun := fun q => (q.2, q.1), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let sw1 : (TaggedClopen.copies k (G.sideSet true) (G.isClopen_sideSet true)).Pt ≃ G.sideSet true × Fin k :=
        { toFun := fun q => (q.2, q.1), invFun := fun p => ⟨p.2, p.1⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact (sw1.bijective.comp (e.bij.comp sw0.bijective)) }

/-- Convert a clopen perfect matching on `k` copies to a `TaggedEquiv` between `copies k V₀` and `copies k V₁`! -/
def taggedEquivOfClopenPerfect {G : ColorGraph V I} {k : ℕ}
    {inst : ColorGraph.Inst V I k} (hp : G.IsPerfect k inst) (hlc : IsLocallyConstant inst) :
    TaggedEquiv G (TaggedClopen.copies k (G.sideSet false) (G.isClopen_sideSet false))
      (TaggedClopen.copies k (G.sideSet true) (G.isClopen_sideSet true)) := by
  have hsome : ∀ (x : V) (r : Fin k), (inst x r).isSome := hp.2
  let getPair (x : V) (r : Fin k) : I × Fin k := (inst x r).get (hsome x r)
  have hget_lc : ∀ r : Fin k, IsLocallyConstant (fun x : V => getPair x r) := fun r => by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hlc x] with y hy
    exact Option.some.inj (by rw [Option.some_get, Option.some_get, hy])
  have hspec : ∀ x r, inst x r = some (getPair x r) := fun x r => (Option.some_get (hsome x r)).symm
  refine
    { word := fun p => [(getPair p.2.1 p.1).1]
      tgtIdx := fun p => (getPair p.2.1 p.1).2
      word_lc := fun r => ((hget_lc r).comp_continuous continuous_subtypeVal).comp fun cr => [cr.1]
      tgtIdx_lc := fun r => ((hget_lc r).comp_continuous continuous_subtypeVal).comp Prod.snd
      valid := fun p => ⟨(hp.1 p.2.1 p.1 (getPair p.2.1 p.1).1 (getPair p.2.1 p.1).2 (hspec p.2.1 p.1)).1, trivial⟩
      mem_tgt := fun p => by
        have h1 := hp.1 p.2.1 p.1 (getPair p.2.1 p.1).1 (getPair p.2.1 p.1).2 (hspec p.2.1 p.1)
        change G.side (G.turn (getPair p.2.1 p.1).1 p.2.1) = true
        rw [G.changes _ _ h1.1, show G.side p.2.1 = false from p.2.2]; rfl
      bij := by
        refine ⟨?_, ?_⟩
        · rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ h
          have hr' : (getPair x₁.1 r₁).2 = (getPair x₂.1 r₂).2 := congrArg Sigma.fst h
          have hy : G.turn (getPair x₁.1 r₁).1 x₁.1 = G.turn (getPair x₂.1 r₂).1 x₂.1 :=
            congrArg (fun z : (TaggedClopen.copies k (G.sideSet true) (G.isClopen_sideSet true)).Pt => z.2.1) h
          have hb1 := (hp.1 x₁.1 r₁ (getPair x₁.1 r₁).1 (getPair x₁.1 r₁).2 (hspec x₁.1 r₁)).2
          have hb2 := (hp.1 x₂.1 r₂ (getPair x₂.1 r₂).1 (getPair x₂.1 r₂).2 (hspec x₂.1 r₂)).2
          rw [hy, hr'] at hb1
          have hEq := hb1.symm.trans hb2
          injection hEq with hcr
          have hc : (getPair x₁.1 r₁).1 = (getPair x₂.1 r₂).1 := (Prod.mk.inj hcr).1
          have hr : r₁ = r₂ := (Prod.mk.inj hcr).2
          have hx : x₁.1 = x₂.1 := by
            have := congrArg (G.turn (getPair x₁.1 r₁).1) hy
            rwa [G.invol, hc, G.invol] at this
          exact pt_ext hr hx
        · rintro ⟨r', y⟩
          have h1 := hp.1 y.1 r' (getPair y.1 r').1 (getPair y.1 r').2 (hspec y.1 r')
          let x := G.turn (getPair y.1 r').1 y.1
          let r := (getPair y.1 r').2
          have hx0 : G.side x = false := by
            change G.side (G.turn (getPair y.1 r').1 y.1) = false
            rw [G.changes _ _ h1.1, show G.side y.1 = true from y.2]; rfl
          have hgx : getPair x r = ((getPair y.1 r').1, r') :=
            Option.some.inj ((hspec x r).symm.trans h1.2)
          refine ⟨⟨r, ⟨x, hx0⟩⟩, pt_ext (congrArg Prod.snd hgx) ?_⟩
          change G.turn (getPair x r).1 x = y.1
          rw [congrArg Prod.fst hgx]; exact G.invol _ y.1 }

/-- Minimality + compactness lemma (§8.4): on any compact minimal `ColorGraph G` and nonempty
clopen `A`, the entire vertex space `V` embeds into `a` copies of `A` for some finite `a : ℕ`! -/
theorem taggedEmbed_univ_copies_of_minimal [CompactSpace V] (G : ColorGraph V I)
    (hMin : G.Minimal) {A : Set V} (hAcl : IsClopen A) (hAne : A.Nonempty) :
    ∃ a : ℕ, TaggedEmbed G (TaggedClopen.single Set.univ isClopen_univ) (TaggedClopen.copies a A hAcl) := by
  -- For every `x : V`, by minimality there is a valid word `w` with `colorWalkEnd G w x ∈ A`!
  have hcover : ∀ x : V, ∃ w : List I, colorWalkValid G w x ∧ colorWalkEnd G w x ∈ A := by
    intro x
    obtain ⟨y, hyA, hreach⟩ := mem_closure_iff.mp (hMin x hAne.some) A hAcl.isOpen hAne.some_mem
    obtain ⟨w, hval, hend⟩ := exists_colorWalk_of_reachable hreach
    exact ⟨w, hval, hend ▸ hyA⟩
  let covSet (w : List I) : Set V := {x : V | colorWalkValid G w x ∧ colorWalkEnd G w x ∈ A}
  have hcov_clopen : ∀ w : List I, IsClopen (covSet w) := fun w =>
    (isClopen_colorWalkValid G w).inter (hAcl.preimage (colorWalkEnd_continuous G w))
  have hun : Set.univ ⊆ ⋃ w : List I, covSet w := fun x _ => by
    obtain ⟨w, hv, hA⟩ := hcover x; exact Set.mem_iUnion.mpr ⟨w, hv, hA⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover covSet (fun w => (hcov_clopen w).isOpen) hun
  let L := F.toList
  let n := L.length
  let wFun (j : Fin n) : List I := L.get j
  -- Disjointify `covSet (wFun j)` by taking the FIRST index `j` covering `x`!
  let piece (j : Fin n) : Set V := covSet (wFun j) \ ⋃ (i : Fin n) (_ : i < j), covSet (wFun i)
  have hpiece_clopen : ∀ j : Fin n, IsClopen (piece j) := fun j =>
    (hcov_clopen (wFun j)).diff ⟨isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => (hcov_clopen (wFun i)).isClosed,
      isOpen_iUnion fun i => isOpen_iUnion fun _ => (hcov_clopen (wFun i)).isOpen⟩
  have hpiece_cov : ∀ x : V, ∃ j : Fin n, x ∈ piece j := fun x => by
    have hex : ∃ k : ℕ, ∃ hk : k < n, x ∈ covSet (wFun ⟨k, hk⟩) := by
      have hx := hFcov (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hx
      obtain ⟨w, hwF, hxw⟩ := hx
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hwF)
      have hEq : wFun ⟨k, hk⟩ = w := hget
      exact ⟨k, hk, hEq.symm ▸ hxw⟩
    let k0 := Nat.find hex
    obtain ⟨hk0, hxk0⟩ := Nat.find_spec hex
    refine ⟨⟨k0, hk0⟩, hxk0, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi hxi
    exact Nat.find_min hex hi ⟨i.2, hxi⟩
  have hpiece_disj : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → Disjoint (piece j₁) (piece j₂) := fun j₁ j₂ hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun x h1 h2 => h2.2 (Set.mem_iUnion₂.mpr ⟨j₁, hlt, h1.1⟩)
    · exact Set.disjoint_right.mpr fun x h2 h1 => h1.2 (Set.mem_iUnion₂.mpr ⟨j₂, hgt, h2.1⟩)
  -- Build complement `D` inside `copies n A`: on tag `j`, `A \ (colorWalkEnd G (wFun j) '' piece j)`!
  let imgJ (j : Fin n) : Set V := colorWalkEnd G (wFun j) '' piece j
  have himgJ_clopen : ∀ j : Fin n, IsClopen (imgJ j) := fun j =>
    ⟨(colorWalkEnd_homeo G (wFun j)).isClosedMap _ (hpiece_clopen j).isClosed,
     (colorWalkEnd_homeo G (wFun j)).isOpenMap _ (hpiece_clopen j).isOpen⟩
  let D : TaggedClopen V := ⟨Fin n, fun j => A \ imgJ j, fun j => hAcl.diff (himgJ_clopen j)⟩
  let idxOf (x : V) : Fin n := (hpiece_cov x).choose
  have hidx_mem : ∀ x : V, x ∈ piece (idxOf x) := fun x => (hpiece_cov x).choose_spec
  have hidx_lc : IsLocallyConstant idxOf := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    filter_upwards [(hpiece_clopen (idxOf x)).isOpen.mem_nhds (hidx_mem x)] with y hy
    by_contra hne
    exact Set.disjoint_left.mp (hpiece_disj (idxOf y) (idxOf x) hne) (hidx_mem y) hy
  refine ⟨n, D, ⟨{
    word := fun p => match p with | ⟨Sum.inl (), x⟩ => wFun (idxOf x.1) | ⟨Sum.inr _, _⟩ => []
    tgtIdx := fun p => match p with | ⟨Sum.inl (), x⟩ => idxOf x.1 | ⟨Sum.inr j, _⟩ => j
    word_lc := fun i => by
      cases i with
      | inl u => cases u; exact (hidx_lc.comp_continuous continuous_subtypeVal).comp wFun
      | inr j => exact .const []
    tgtIdx_lc := fun i => by
      cases i with
      | inl u => cases u; exact hidx_lc.comp_continuous continuous_subtypeVal
      | inr j => exact .const j
    valid := fun p => by
      rcases p with ⟨⟨⟩ | j, x⟩
      · exact (hidx_mem x.1).1.1
      · trivial
    mem_tgt := fun p => by
      rcases p with ⟨⟨⟩ | j, x⟩
      · exact (hidx_mem x.1).1.2
      · exact x.2.1
    bij := by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟩ | j₁, x₁⟩ ⟨⟨⟩ | j₂, x₂⟩ h
        · have hj : idxOf x₁.1 = idxOf x₂.1 := congrArg Sigma.fst h
          have he : colorWalkEnd G (wFun (idxOf x₁.1)) x₁.1 = colorWalkEnd G (wFun (idxOf x₂.1)) x₂.1 := by
            have h2 : ∀ (p q : (TaggedClopen.copies n A hAcl).Pt), p = q → p.2.1 = q.2.1 := by rintro _ _ rfl; rfl
            exact h2 _ _ h
          rw [hj] at he
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext ((colorWalkEnd_homeo G (wFun (idxOf x₂.1))).injective he)))
        · have hj : idxOf x₁.1 = j₂ := congrArg Sigma.fst h
          have he : colorWalkEnd G (wFun (idxOf x₁.1)) x₁.1 = x₂.1 := by
            have h2 : ∀ (p q : (TaggedClopen.copies n A hAcl).Pt), p = q → p.2.1 = q.2.1 := by rintro _ _ rfl; rfl
            exact h2 _ _ h
          rw [hj] at he
          exact (x₂.2.2 ⟨x₁.1, hj ▸ hidx_mem x₁.1, he⟩).elim
        · have hj : j₁ = idxOf x₂.1 := congrArg Sigma.fst h
          have he : x₁.1 = colorWalkEnd G (wFun (idxOf x₂.1)) x₂.1 := by
            have h2 : ∀ (p q : (TaggedClopen.copies n A hAcl).Pt), p = q → p.2.1 = q.2.1 := by rintro _ _ rfl; rfl
            exact h2 _ _ h
          rw [← hj] at he
          exact (x₁.2.2 ⟨x₂.1, hj.symm ▸ hidx_mem x₂.1, he.symm⟩).elim
        · have hj : j₁ = j₂ := congrArg Sigma.fst h; subst hj
          have he : x₁.1 = x₂.1 := by
            have h2 : ∀ (p q : (TaggedClopen.copies n A hAcl).Pt), p = q → p.2.1 = q.2.1 := by rintro _ _ rfl; rfl
            exact h2 _ _ h
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext he))
      · rintro ⟨j, ⟨y, hyA⟩⟩
        by_cases hy : y ∈ imgJ j
        · rcases hy with ⟨x, hxP, rfl⟩
          have hix : idxOf x = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hpiece_disj (idxOf x) j hne) (hidx_mem x) hxP
          refine ⟨⟨Sum.inl (), ⟨x, trivial⟩⟩, pt_ext hix (congrArg (fun u => colorWalkEnd G (wFun u) x) hix)⟩
        · exact ⟨⟨Sum.inr j, ⟨y, hyA, hy⟩⟩, rfl⟩ }⟩⟩

/-- Any clopen subset `U ⊆ V` embeds into `single Set.univ`! -/
theorem taggedEmbed_subset_univ (G : ColorGraph V I) {U : Set V} (hU : IsClopen U) :
    TaggedEmbed G (TaggedClopen.single U hU) (TaggedClopen.single Set.univ isClopen_univ) := by
  refine ⟨TaggedClopen.single Uᶜ hU.compl, ⟨?_, ⟩⟩ |> fun h => h
  exact (TaggedEquiv.unionDisj G hU hU.compl disjoint_compl_right).trans
    (TaggedEquiv.reindex G (Equiv.refl Unit) (fun _ => Set.union_compl_self U))

end WordEquiv

end Words
end Paper3
