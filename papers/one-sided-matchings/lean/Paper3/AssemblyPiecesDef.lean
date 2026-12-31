import Paper3.AssemblyMatches

/-!
# Paper 3, §7.2: Colored piece family `assembledPieces` and domain/same-index disjointness
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssemblyProof

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-! #### Step 5: Colored pieces and pairwise disjointness -/

def assembledPieces (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (p : PieceIdx d hd g) : ColoredPiece B.MAll d :=
  match p with
  | .oldT0 c => ⟨Sum.inl (BaseIdx.oldT0 c), (B.MAll (Sum.inl (BaseIdx.oldT0 c))).dom, subset_rfl, c⟩
  | .oldT1 c => ⟨Sum.inl (BaseIdx.oldT1 c), (B.MAll (Sum.inl (BaseIdx.oldT1 c))).dom, subset_rfl, c⟩
  | .oldU0 c => ⟨Sum.inl (BaseIdx.oldU0 c), (B.MAll (Sum.inl (BaseIdx.oldU0 c))).dom, subset_rfl, c⟩
  | .oldU1 c => ⟨Sum.inl (BaseIdx.oldU1 c), (B.MAll (Sum.inl (BaseIdx.oldU1 c))).dom, subset_rfl, c⟩
  | .term0 c => ⟨Sum.inl BaseIdx.term0,
      (embOld0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (slice0 hd hm aT0 aT1 aU0 aU1 g c),
      fun _ h => let ⟨t, _, ht⟩ := h; ⟨t, trivial, ht⟩, c.1⟩
  | .term1 c => ⟨Sum.inl BaseIdx.term1,
      (embR0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c),
      fun _ h => let ⟨t, _, ht⟩ := h; ⟨t, trivial, ht⟩, c.1⟩
  | .qId => ⟨Sum.inl BaseIdx.qId, (B.MAll (Sum.inl BaseIdx.qId)).dom, subset_rfl, ⟨0, by omega⟩⟩
  | .qRot => ⟨Sum.inl BaseIdx.qRot, (B.MAll (Sum.inl BaseIdx.qRot)).dom, subset_rfl, ⟨1, by omega⟩⟩
  | .rj0 k c z => ⟨Sum.inr (NewIdx.rj0 k c z), (B.MAll (Sum.inr (NewIdx.rj0 k c z))).dom, subset_rfl,
      palettePerm hd c.1 ⟨k.1 + 3, by omega⟩⟩
  | .rj1 k c z => ⟨Sum.inr (NewIdx.rj1 k c z), (B.MAll (Sum.inr (NewIdx.rj1 k c z))).dom, subset_rfl,
      palettePerm hd c.1 ⟨k.1 + 3, by omega⟩⟩
  | .qExtra k => ⟨Sum.inr (NewIdx.qExtra k), (B.MAll (Sum.inr (NewIdx.qExtra k))).dom, subset_rfl,
      ⟨k.1 + 3, by omega⟩⟩
  | .beta => ⟨Sum.inr NewIdx.beta, (B.MAll (Sum.inr NewIdx.beta)).dom, subset_rfl, cThree d hd⟩
  | .gamma => ⟨Sum.inr NewIdx.gamma, (B.MAll (Sum.inr NewIdx.gamma)).dom, subset_rfl, cThree d hd⟩
  | .alphaJ0 c z => ⟨Sum.inr (NewIdx.alpha c z),
      (embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z),
      fun x hx => by
        change x ∈ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).1
        dsimp only [newDom]; split_ifs
        · exact Or.inr hx
        · exact hx,
      c.1⟩
  | .alphaR0 c => ⟨Sum.inr (NewIdx.alpha c (visBoxZero g)),
      (embR0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c),
      fun x hx => by
        change x ∈ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c (visBoxZero g))).1
        simp only [newDom, ↓reduceIte]; exact Or.inl hx,
      palettePerm hd c.1 ⟨0, by omega⟩⟩

theorem assembledPieces_rng_full (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (p : PieceIdx d hd g)
    (hdom : (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).dom = (B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).idx).dom) :
    (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).rng.1 =
      (B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p).idx).rng.1 := by
  ext y; rw [ColoredPiece.mem_rng_iff, hdom]
  exact ⟨fun ⟨hy, _⟩ => hy, fun hy => ⟨hy, ((B.MAll _).equiv.symm ⟨y, hy⟩).2⟩⟩

theorem assembledPieces_rng_term0 (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (c : ColClass d hd) :
    (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term0 c)).rng.1 =
      ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).imageClopen (slice0 hd hm aT0 aT1 aU0 aU1 g c)).1 := by
  ext y; rw [ColoredPiece.mem_rng_iff]
  constructor
  · rintro ⟨hy, hdom⟩
    rcases hy with ⟨t, _, rfl⟩
    have hsymm : ((B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term0 c)).idx).equiv.symm
        ⟨(embR1 ..).toFun t, ⟨t, trivial, rfl⟩⟩).1 = (embOld0 ..).toFun t :=
      ClopenEmb.matching_symm_apply (embOld0 ..) (embR1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (B.MAll (Sum.inl BaseIdx.term0)).disj (Homeomorph.refl _) ⟨t, trivial⟩ ⟨t, trivial, rfl⟩
    rw [hsymm] at hdom
    rcases hdom with ⟨t', ht', hEq⟩
    have htt : t' = t := (embOld0 ..).inj hEq
    exact ⟨t, htt ▸ ht', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, trivial, rfl⟩, ?_⟩
    have hsymm : ((B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term0 c)).idx).equiv.symm
        ⟨(embR1 ..).toFun t, ⟨t, trivial, rfl⟩⟩).1 = (embOld0 ..).toFun t :=
      ClopenEmb.matching_symm_apply (embOld0 ..) (embR1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (B.MAll (Sum.inl BaseIdx.term0)).disj (Homeomorph.refl _) ⟨t, trivial⟩ ⟨t, trivial, rfl⟩
    rw [hsymm]; exact ⟨t, ht, rfl⟩

theorem assembledPieces_rng_term1 (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (c : ColClass d hd) :
    (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term1 c)).rng.1 =
      ((embOld1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 := by
  ext y; rw [ColoredPiece.mem_rng_iff]
  constructor
  · rintro ⟨hy, hdom⟩
    rcases hy with ⟨t, _, rfl⟩
    have hsymm : ((B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term1 c)).idx).equiv.symm
        ⟨(embOld1 ..).toFun t, ⟨t, trivial, rfl⟩⟩).1 = (embR0 ..).toFun t :=
      ClopenEmb.matching_symm_apply (embR0 ..) (embOld1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (B.MAll (Sum.inl BaseIdx.term1)).disj (Homeomorph.refl _) ⟨t, trivial⟩ ⟨t, trivial, rfl⟩
    rw [hsymm] at hdom
    rcases hdom with ⟨t', ht', hEq⟩
    have htt : t' = t := (embR0 ..).inj hEq
    exact ⟨t, htt ▸ ht', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, trivial, rfl⟩, ?_⟩
    have hsymm : ((B.MAll (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term1 c)).idx).equiv.symm
        ⟨(embOld1 ..).toFun t, ⟨t, trivial, rfl⟩⟩).1 = (embR0 ..).toFun t :=
      ClopenEmb.matching_symm_apply (embR0 ..) (embOld1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
        (B.MAll (Sum.inl BaseIdx.term1)).disj (Homeomorph.refl _) ⟨t, trivial⟩ ⟨t, trivial, rfl⟩
    rw [hsymm]; exact ⟨t, ht, rfl⟩

theorem assembledPieces_disj_same (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ p₁ p₂ : PieceIdx d hd g, p₁ ≠ p₂ →
      (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₁).idx = (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₂).idx →
      Disjoint (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₁).dom.1
        (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₂).dom.1 := by
  intro p₁ p₂ hne hidx
  rw [Set.disjoint_left]; intro x h1 h2
  cases p₁ <;> cases p₂ <;> simp only [assembledPieces] at hidx h1 h2 <;> cases hidx
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · rcases h1 with ⟨t₁, ht₁, rfl⟩; rcases h2 with ⟨t₂, ht₂, hEq⟩
    have htt := (embOld0 ..).inj hEq; subst htt
    exact hne (congrArg (PieceIdx.term0 (g := g)) (Subtype.ext (ht₁.symm.trans ht₂)))
  · rcases h1 with ⟨t₁, ht₁, rfl⟩; rcases h2 with ⟨t₂, ht₂, hEq⟩
    have htt := (embR0 ..).inj hEq; subst htt
    exact hne (congrArg (PieceIdx.term1 (g := g)) (Subtype.ext (ht₁.symm.trans ht₂)))
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  · rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  · exact hne rfl

theorem assembledPieces_disj_dom (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ p₁ p₂ : PieceIdx d hd g, p₁ ≠ p₂ →
      (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₁).col = (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₂).col →
      Disjoint (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₁).dom.1
        (assembledPieces hd hm aT0 aT1 aU0 aU1 g B p₂).dom.1 := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  let MAll := B.MAll
  have hMAll0 := B.hMAll0
  intro p₁ p₂ hne hcol
  change (pieces p₁).col = (pieces p₂).col at hcol
  change Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1
  rw [Set.disjoint_left]; intro x h1 h2
  · -- Split by which summand `x` lives in!
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
    · -- `T₀` (side 0): only `oldT0` and `term0`!
      have hmemT0 : ∀ p : PieceIdx d hd g, (embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xT0 ∈ (pieces p).dom.1 →
          (∃ c, p = PieceIdx.oldT0 c ∧ xT0 ∈ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active c) ∨
          (∃ c hx, p = PieceIdx.term0 c ∧ theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT0, hx⟩) = c.1) := by
        intro p hp; cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact ⟨_, rfl, (embT0 ..).inj hEq ▸ ha⟩
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · have hax : a = xT0 := (embT0 ..).inj hEq; subst hax; right; exact ⟨_, ha, rfl, hc⟩
          · cases hEq
        all_goals
          first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
      rcases hmemT0 p₁ h1 with ⟨c₁, rfl, ha₁⟩ | ⟨c₁, hx₁, rfl, hc₁⟩ <;>
      rcases hmemT0 p₂ h2 with ⟨c₂, rfl, ha₂⟩ | ⟨c₂, hx₂, rfl, hc₂⟩
      · exact hne (congrArg PieceIdx.oldT0 hcol)
      · have hnot := (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT0, hx₂⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₂, ← hcol] at hnot; exact hnot ha₁
      · have hnot := (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨xT0, hx₁⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₁, hcol] at hnot; exact hnot ha₂
      · exact hne (congrArg PieceIdx.term0 (Subtype.ext hcol))
    · -- `T₁` (side 0): ONLY `oldT1`!
      have hmem : ∀ p : PieceIdx d hd g, (embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xT1 ∈ (pieces p).dom.1 →
          ∃ c, p = PieceIdx.oldT1 c := fun p hp => by
        cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨_, _, h⟩; cases h
        · exact ⟨_, rfl⟩
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
      obtain ⟨c₁, rfl⟩ := hmem p₁ h1; obtain ⟨c₂, rfl⟩ := hmem p₂ h2
      exact hne (congrArg PieceIdx.oldT1 hcol)
    · -- `U₀` (side 0): only `oldU0` and `term0`!
      have hmemU0 : ∀ p : PieceIdx d hd g, (embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xU0 ∈ (pieces p).dom.1 →
          (∃ c, p = PieceIdx.oldU0 c ∧ xU0 ∈ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active c) ∨
          (∃ c hx, p = PieceIdx.term0 c ∧ theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU0, hx⟩) = c.1) := by
        intro p hp; cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact ⟨_, rfl, (embU0 ..).inj hEq ▸ ha⟩
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · cases hEq
          · have hax : a = xU0 := (embU0 ..).inj hEq; subst hax; right; exact ⟨_, ha, rfl, hc⟩
        all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
      rcases hmemU0 p₁ h1 with ⟨c₁, rfl, ha₁⟩ | ⟨c₁, hx₁, rfl, hc₁⟩ <;>
      rcases hmemU0 p₂ h2 with ⟨c₂, rfl, ha₂⟩ | ⟨c₂, hx₂, rfl, hc₂⟩
      · exact hne (congrArg PieceIdx.oldU0 hcol)
      · have hnot := (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU0, hx₂⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₂, ← hcol] at hnot; exact hnot ha₁
      · have hnot := (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨xU0, hx₁⟩)).2
        dsimp only [pieces, assembledPieces] at hnot hcol; rw [hc₁, hcol] at hnot; exact hnot ha₂
      · exact hne (congrArg PieceIdx.term0 (Subtype.ext hcol))
    · -- `U₁` (side 0): ONLY `oldU1`!
      have hmem : ∀ p : PieceIdx d hd g, (embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun xU1 ∈ (pieces p).dom.1 →
          ∃ c, p = PieceIdx.oldU1 c := fun p hp => by
        cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · exact ⟨_, rfl⟩
        · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        all_goals first | (rcases hp with ⟨_, _, h⟩; cases h) | (rcases hp with ⟨_, h⟩; cases h)
      obtain ⟨c₁, rfl⟩ := hmem p₁ h1; obtain ⟨c₂, rfl⟩ := hmem p₂ h2
      exact hne (congrArg PieceIdx.oldU1 hcol)
    · -- `R₁` (side 1): NO piece has `dom` in `R₁`!
      have h0 := hMAll0 (pieces p₁).idx ((pieces p₁).sub_dom h1); cases h0
    · -- `R₀` (side 0): only `term1 c`, `rj1 k c z`, `alphaR0 c` for the unique `(c, z)` of `tR0`!
      let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g tR0, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g tR0).1⟩
      let z₀ : GBox g := theta1Deficit hd hm aT0 aT1 aU0 aU1 g tR0
      have hmemR0 : ∀ p : PieceIdx d hd g, (embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun tR0 ∈ (pieces p).dom.1 →
          p = PieceIdx.term1 c₀ ∨ (∃ k, p = PieceIdx.rj1 k c₀ z₀) ∨ p = PieceIdx.alphaR0 c₀ := fun p hp => by
        cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        · rcases hp with ⟨t', ht', hEq⟩; have := (embR0 ..).inj hEq; subst this
          exact Or.inl (congrArg PieceIdx.term1 (Subtype.ext ht'.symm))
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨t', ht', hEq⟩; have := (embR0 ..).inj hEq; subst this
          exact Or.inr (Or.inl ⟨_, by rw [show _ = c₀ from Subtype.ext ht'.1.symm, show _ = z₀ from ht'.2.symm]⟩)
        · rcases hp with ⟨_, h⟩; cases h
        · rcases hp with ⟨_, h⟩; cases h
        · rcases hp with ⟨_, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨t', ht', hEq⟩; have := (embR0 ..).inj hEq; subst this
          exact Or.inr (Or.inr (congrArg PieceIdx.alphaR0 (Subtype.ext ht'.symm)))
      rcases hmemR0 p₁ h1 with rfl | ⟨k₁, rfl⟩ | rfl <;>
      rcases hmemR0 p₂ h2 with rfl | ⟨k₂, rfl⟩ | rfl
      · exact hne rfl
      · exact hpp_ne_one c₀ k₂ hcol.symm
      · exact hpp_zero_ne_one c₀ hcol.symm
      · exact hpp_ne_one c₀ k₁ hcol
      · have hk : k₁ = k₂ := Fin.ext (by
          have := Fin.ext_iff.mp ((palettePerm hd c₀.1).injective hcol); dsimp only at this; omega)
        exact hne (by rw [hk])
      · exact hpp_ne_zero c₀ k₁ hcol
      · exact hpp_zero_ne_one c₀ hcol
      · exact hpp_ne_zero c₀ k₂ hcol.symm
      · exact hne rfl
    · -- `J₀` (side 0): only `rj0 k c₀ z₀`, `gamma`, `alphaJ0 c₀ z₀`!
      let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g tJ0, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g tJ0).1⟩
      let z₀ : GBox g := theta0Deficit hd hm aT0 aT1 aU0 aU1 g tJ0
      have hmemJ0 : ∀ p : PieceIdx d hd g, (embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun tJ0 ∈ (pieces p).dom.1 →
          (∃ k, p = PieceIdx.rj0 k c₀ z₀) ∨ p = PieceIdx.gamma ∨ p = PieceIdx.alphaJ0 c₀ z₀ := fun p hp => by
        cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨t', ht', hEq⟩; have := (embJ0 ..).inj hEq; subst this
          exact Or.inl ⟨_, by rw [show _ = c₀ from Subtype.ext ht'.1.symm, show _ = z₀ from ht'.2.symm]⟩
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, h⟩; cases h
        · rcases hp with ⟨_, h⟩; cases h
        · exact Or.inr (Or.inl rfl)
        · rcases hp with ⟨t', ht', hEq⟩; have := (embJ0 ..).inj hEq; subst this
          exact Or.inr (Or.inr (by rw [show _ = c₀ from Subtype.ext ht'.1.symm, show _ = z₀ from ht'.2.symm]))
        · rcases hp with ⟨_, _, h⟩; cases h
      rcases hmemJ0 p₁ h1 with ⟨k₁, rfl⟩ | rfl | rfl <;>
      rcases hmemJ0 p₂ h2 with ⟨k₂, rfl⟩ | rfl | rfl
      · have hk : k₁ = k₂ := Fin.ext (by
          have := Fin.ext_iff.mp ((palettePerm hd c₀.1).injective hcol); dsimp only at this; omega)
        exact hne (by rw [hk])
      · exact hpp_ne_three c₀ k₁ hcol
      · exact hpp_ne_one c₀ k₁ hcol
      · exact hpp_ne_three c₀ k₂ hcol.symm
      · exact hne rfl
      · exact c₀.2 hcol.symm
      · exact hpp_ne_one c₀ k₂ hcol.symm
      · exact c₀.2 hcol
      · exact hne rfl
    · -- `J₁` (side 1): NO piece has `dom` in `J₁`!
      have h0 := hMAll0 (pieces p₁).idx ((pieces p₁).sub_dom h1); cases h0
    · -- `Q₀` (side 0): only `qId`, `qRot`, `beta`, `qExtra k`!
      have hmemQ0 : ∀ p : PieceIdx d hd g, (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q0 ∈ (pieces p).dom.1 →
          p = PieceIdx.qId ∨ p = PieceIdx.qRot ∨ p = PieceIdx.beta ∨ ∃ k, p = PieceIdx.qExtra k := fun p hp => by
        cases p <;> simp only [pieces] at hp
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hp with ⟨_, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
        · rcases hp with ⟨_, _, h⟩; cases h
      rcases hmemQ0 p₁ h1 with rfl | rfl | rfl | ⟨k₁, rfl⟩ <;>
      rcases hmemQ0 p₂ h2 with rfl | rfl | rfl | ⟨k₂, rfl⟩ <;>
      (try exact hne rfl) <;>
      · simp only [pieces, assembledPieces, cThree, Fin.ext_iff] at hcol
        first | omega | exact hne (congrArg PieceIdx.qExtra (Fin.ext (by omega)))
    · -- `Q₁` (side 1): NO piece has `dom` in `Q₁`!
      have h0 := hMAll0 (pieces p₁).idx ((pieces p₁).sub_dom h1); cases h0


end ConcreteAssemblyProof
end Assembly
end Paper3
