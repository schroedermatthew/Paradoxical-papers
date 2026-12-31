import Paper3.AssemblyEdges

/-!
# Paper 3, §§7.3 & 8.2: Nonexistence of invariant probability (`assembled_noProb`) and vector-charge double counting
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

theorem assembled_noProb (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ¬ (assembledG hd hm aT0 aT1 aU0 aU1 g B).HasInvariantProb := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  have : CompactSpace (AssembledV hd hm aT0 aT1 aU0 aU1 g P) := B.C.hVC.compact
  let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
  let MAll := B.MAll
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  have hMinimal := assembled_minimal hd hm aT0 aT1 aU0 aU1 g B
  have hrng_full := assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B
  have hdisj_same := assembledPieces_disj_same hd hm aT0 aT1 aU0 aU1 g B
  let cStarClass := Assembly.cStarClass hd
  change ¬ G.HasInvariantProb
  ·
    rintro ⟨ν⟩
    have hpos : ∀ (U : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g P)), IsClopen U → U.Nonempty → 0 < ν.val U :=
      fun _ hU hne => invariantProb_pos_of_minimal hMinimal ν hU hne
    -- Mass of a `ColoredPiece` domain equals mass of its range!
    have hpiece_eq : ∀ p : PieceIdx d hd g, ν.val (pieces p).rng.1 = ν.val (pieces p).dom.1 := fun p => by
      have himg : G.turn (pieces p).col '' (pieces p).dom.1 = (pieces p).rng.1 := by
        ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B p hx]; exact (pieces p).apply_mem_rng hx
        · intro hy
          refine ⟨((MAll (pieces p).idx).equiv.symm ⟨y, (pieces p).rng_sub hy⟩).1, (pieces p).symm_mem_dom hy, ?_⟩
          rw [assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B p ((pieces p).symm_mem_dom hy)]
          exact congrArg Subtype.val ((MAll (pieces p).idx).equiv.right_inv ⟨y, (pieces p).rng_sub hy⟩)
      rw [← himg]
      exact ν.inv_active (pieces p).col (pieces p).dom.2 fun x hx =>
        (colorGraphOfPieces_active_iff ..).mpr ⟨p, rfl, Or.inl hx⟩
    -- 1. `ν(Q₀) = ν(R₁) + ν(J₁)` from `beta`!
    have hEq_beta : ν.val ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 +
        ν.val ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 =
        ν.val ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 := by
      have hdj : Disjoint ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1
          ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 :=
        Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
      rw [← ν.add_disjoint _ _ ((embR1 ..).rangeClopen).2 ((embJ1 ..).rangeClopen).2 hdj]
      have h1 := hpiece_eq PieceIdx.beta
      rw [hrng_full PieceIdx.beta rfl] at h1; exact h1
    -- 2. `ν(Q₁) = ν(Q₀)` from `qId`!
    have hEq_qId : ν.val ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 =
        ν.val ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 := by
      have h1 := hpiece_eq PieceIdx.qId
      rw [hrng_full PieceIdx.qId rfl] at h1
      change ν.val (MAll (Sum.inl BaseIdx.qId)).rng.1 = ν.val (MAll (Sum.inl BaseIdx.qId)).dom.1 at h1
      have h0 : (MAll (Sum.inl BaseIdx.qId)).dom.1 = ((embQ0 ..).rangeClopen).1 := by
        ext z; simp [MAll, baseM, ClopenEmb.matching, ClopenEmb.imageClopen, ClopenEmb.rangeClopen]
      have h2 : (MAll (Sum.inl BaseIdx.qId)).rng.1 = ((embQ1 ..).rangeClopen).1 := by
        ext z; simp [MAll, baseM, ClopenEmb.matching, ClopenEmb.imageClopen, ClopenEmb.rangeClopen]
      rwa [h0, h2] at h1
    -- 3. `ν(Q₁) = ν(J₀)` from `gamma`!
    have hEq_gamma : ν.val ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 =
        ν.val ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 := by
      have h1 := hpiece_eq PieceIdx.gamma
      rw [hrng_full PieceIdx.gamma rfl] at h1; exact h1
    -- 4. `ν(J₁) = ν(R₀) + ν(J₀)` from summing `alphaJ0 c z` and `alphaR0 c`!
    have hEq_alpha : ν.val ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 =
        ν.val ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 +
        ν.val ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 := by
      let αIdx := (ColClass d hd × GBox g) ⊕ ColClass d hd
      let toP : αIdx → PieceIdx d hd g := Sum.elim (fun p => PieceIdx.alphaJ0 p.1 p.2) PieceIdx.alphaR0
      have hdom_un : (⋃ i ∈ (Finset.univ : Finset αIdx), (pieces (toP i)).dom.1) =
          ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 ∪
          ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_union]
        constructor
        · rintro ⟨⟨c, z⟩ | c, hx⟩
          · rcases hx with ⟨t, _, rfl⟩; exact Or.inr ⟨t, rfl⟩
          · rcases hx with ⟨t, _, rfl⟩; exact Or.inl ⟨t, rfl⟩
        · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
          · exact ⟨Sum.inr ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩, ⟨t, rfl, rfl⟩⟩
          · exact ⟨Sum.inl (⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩,
              theta0Deficit hd hm aT0 aT1 aU0 aU1 g t), ⟨t, ⟨rfl, rfl⟩, rfl⟩⟩
      have hrng_un : (⋃ i ∈ (Finset.univ : Finset αIdx), (pieces (toP i)).rng.1) =
          ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 := by
        ext y; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
        constructor
        · rintro ⟨⟨c, z⟩ | c, hy⟩
          · rcases (pieces (PieceIdx.alphaJ0 c z)).rng_sub hy with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
          · rcases (pieces (PieceIdx.alphaR0 c)).rng_sub hy with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
          generalize hzDef : theta1Deficit hd hm aT0 aT1 aU0 aU1 g t = z₀
          have hmem : (embJ1 ..).toFun t ∈ (MAll (Sum.inr (NewIdx.alpha c₀ z₀))).rng.1 := ⟨t, ⟨rfl, hzDef⟩, rfl⟩
          let pre := (MAll (Sum.inr (NewIdx.alpha c₀ z₀))).equiv.symm ⟨(embJ1 ..).toFun t, hmem⟩
          have hpre := pre.2
          change pre.1 ∈ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c₀ z₀)).1 at hpre
          dsimp only [newDom] at hpre
          by_cases hz : z₀ = visBoxZero g
          · subst hz
            simp only [↓reduceIte] at hpre
            rcases hpre with hR | hJ
            · exact ⟨Sum.inr c₀, (ColoredPiece.mem_rng_iff (pieces (PieceIdx.alphaR0 c₀)) _).mpr ⟨hmem, hR⟩⟩
            · exact ⟨Sum.inl (c₀, visBoxZero g), (ColoredPiece.mem_rng_iff (pieces (PieceIdx.alphaJ0 c₀ (visBoxZero g))) _).mpr ⟨hmem, hJ⟩⟩
          · simp only [hz, ↓reduceIte] at hpre
            exact ⟨Sum.inl (c₀, z₀), (ColoredPiece.mem_rng_iff (pieces (PieceIdx.alphaJ0 c₀ z₀)) _).mpr ⟨hmem, hpre⟩⟩
      have hdom_disj : ((Finset.univ : Finset αIdx) : Set αIdx).PairwiseDisjoint (fun i => (pieces (toP i)).dom.1) := by
        intro i _ j _ hij
        change Disjoint _ _; rw [Set.disjoint_left]; intro x h1 h2
        rcases i with ⟨c₁, z₁⟩ | c₁ <;> rcases j with ⟨c₂, z₂⟩ | c₂
        · rcases h1 with ⟨t₁, ht₁, rfl⟩; rcases h2 with ⟨t₂, ht₂, hEq⟩
          have := (embJ0 ..).inj hEq; subst this
          exact hij (congrArg Sum.inl (Prod.ext (Subtype.ext (ht₁.1.symm.trans ht₂.1)) (ht₁.2.symm.trans ht₂.2)))
        · rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
        · rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
        · rcases h1 with ⟨t₁, ht₁, rfl⟩; rcases h2 with ⟨t₂, ht₂, hEq⟩
          have := (embR0 ..).inj hEq; subst this
          exact hij (congrArg Sum.inr (Subtype.ext (ht₁.symm.trans ht₂)))
      have hrng_disj : ((Finset.univ : Finset αIdx) : Set αIdx).PairwiseDisjoint (fun i => (pieces (toP i)).rng.1) := by
        intro i _ j _ hij
        change Disjoint _ _; rw [Set.disjoint_left]; intro y h1 h2
        rcases i with ⟨c₁, z₁⟩ | c₁ <;> rcases j with ⟨c₂, z₂⟩ | c₂
        · rcases (pieces _).rng_sub h1 with ⟨t₁, ht₁, rfl⟩
          rcases (pieces _).rng_sub h2 with ⟨t₂, ht₂, hEq⟩
          have := (embJ1 ..).inj hEq; subst this
          exact hij (congrArg Sum.inl (Prod.ext (Subtype.ext (ht₁.1.symm.trans ht₂.1)) (ht₁.2.symm.trans ht₂.2)))
        · rcases (pieces _).rng_sub h1 with ⟨t₁, ht₁, rfl⟩
          rcases (pieces _).rng_sub h2 with ⟨t₂, ht₂, hEq⟩
          have := (embJ1 ..).inj hEq; subst this
          have hc : c₁ = c₂ := Subtype.ext (ht₁.1.symm.trans ht₂.1)
          have hz : z₁ = visBoxZero g := ht₁.2.symm.trans ht₂.2
          subst hc; subst hz
          have hd1 := ((ColoredPiece.mem_rng_iff ..).mp h1).2
          have hd2 := ((ColoredPiece.mem_rng_iff ..).mp h2).2
          exact Set.disjoint_left.mp (hdisj_same (PieceIdx.alphaJ0 c₁ (visBoxZero g)) (PieceIdx.alphaR0 c₁) (by simp) rfl) hd1 hd2
        · rcases (pieces _).rng_sub h1 with ⟨t₁, ht₁, rfl⟩
          rcases (pieces _).rng_sub h2 with ⟨t₂, ht₂, hEq⟩
          have := (embJ1 ..).inj hEq; subst this
          have hc : c₁ = c₂ := Subtype.ext (ht₁.1.symm.trans ht₂.1)
          have hz : z₂ = visBoxZero g := ht₂.2.symm.trans ht₁.2
          subst hc; subst hz
          have hd1 := ((ColoredPiece.mem_rng_iff ..).mp h1).2
          have hd2 := ((ColoredPiece.mem_rng_iff ..).mp h2).2
          exact Set.disjoint_left.mp (hdisj_same (PieceIdx.alphaR0 c₁) (PieceIdx.alphaJ0 c₁ (visBoxZero g)) (by simp) rfl) hd1 hd2
        · rcases (pieces _).rng_sub h1 with ⟨t₁, ht₁, rfl⟩
          rcases (pieces _).rng_sub h2 with ⟨t₂, ht₂, hEq⟩
          have := (embJ1 ..).inj hEq; subst this
          exact hij (congrArg Sum.inr (Subtype.ext (ht₁.1.symm.trans ht₂.1)))
      have hdjRJ : Disjoint ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1
          ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 :=
        Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
      rw [← hrng_un, ν.sum_biUnion Finset.univ (fun i => (pieces (toP i)).rng.1) (fun i _ => (pieces (toP i)).rng.2) hrng_disj,
          ← ν.add_disjoint _ _ ((embR0 ..).rangeClopen).2 ((embJ0 ..).rangeClopen).2 hdjRJ,
          ← hdom_un, ν.sum_biUnion Finset.univ (fun i => (pieces (toP i)).dom.1) (fun i _ => (pieces (toP i)).dom.2) hdom_disj]
      exact Finset.sum_congr rfl fun i _ => hpiece_eq (toP i)
    -- Substitute: `ν(R₀) + ν(R₁) = 0`, contradicting positivity on nonempty clopens `R₀, R₁`!
    have hR0_pos : 0 < ν.val ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 :=
      hpos _ ((embR0 ..).rangeClopen).2 (let ⟨t, _⟩ := cell1_nonempty hd hm aT0 aT1 aU0 aU1 g cStarClass (visBoxZero g); ⟨_, t, rfl⟩)
    have hR1_pos : 0 < ν.val ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 :=
      hpos _ ((embR1 ..).rangeClopen).2 (let ⟨t, _⟩ := cell0_nonempty hd hm aT0 aT1 aU0 aU1 g cStarClass (visBoxZero g); ⟨_, t, rfl⟩)
    linarith

/-! #### Step 9: Vector-charge double-counting identity (`hDoubleCount`, §8.2) -/

theorem assembled_doubleCount (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    ∀ {k : ℕ} (ℓ : AssembledV hd hm aT0 aT1 aU0 aU1 g B.C.P → Fin (d + 1) → ℕ),
      G.ValidLoad ℓ → IsLocallyConstant ℓ → (∀ x, ∑ c : Fin (d + 1), ℓ x c = k) →
      ((k : ℚ) • oneVec (g := g)) =
        ∑ z : GBox g, ((ℓ (xStarPt hd hm aT0 aT1 aU0 aU1 g z) (cStar d) : ℚ) • bVec z) := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  have : CompactSpace (AssembledV hd hm aT0 aT1 aU0 aU1 g P) := B.C.hVC.compact
  let L_Q := B.C.L_Q
  let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
  let MAll := B.MAll
  have hForAll := B.hForAll
  have hMAll0 := B.hMAll0
  have hMAll1 := B.hMAll1
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  have hdisj_dom := assembledPieces_disj_dom hd hm aT0 aT1 aU0 aU1 g B
  have hdisj_rng := assembledPieces_disj_rng hd hm aT0 aT1 aU0 aU1 g B
  have hdisj_same := assembledPieces_disj_same hd hm aT0 aT1 aU0 aU1 g B
  let μV := B.C.μV
  let μT0 := B.C.μT0; let μT1 := B.C.μT1; let μU0 := B.C.μU0; let μU1 := B.C.μU1
  let μTheta0 := B.C.μTheta0; let μTheta1 := B.C.μTheta1; let μQ := B.C.μQ
  have hμV_T0 := B.C.hμV_T0; have hμV_T1 := B.C.hμV_T1
  have hμV_U0 := B.C.hμV_U0; have hμV_U1 := B.C.hμV_U1
  have hμV_R1 := B.C.hμV_R1; have hμV_R0 := B.C.hμV_R0
  have hμV_Old0 := B.C.hμV_Old0; have hμV_Old1 := B.C.hμV_Old1
  have hμV_Q0 := B.C.hμV_Q0; have hμV_Q1 := B.C.hμV_Q1
  have hIT0 := B.C.hIT0; have hIT1 := B.C.hIT1; have hIU0 := B.C.hIU0; have hIU1 := B.C.hIU1
  have hPresQ := B.C.hPresQ
  have hSideDiff_V := B.C.hSideDiff_V
  let cStarClass := Assembly.cStarClass hd
  let xStar := xStarPt hd hm aT0 aT1 aU0 aU1 g (P := P)
  have hxStar_mem := xStarPt_mem hd hm aT0 aT1 aU0 aU1 g (P := P)
  have hxStar_in_alphaDom := xStarPt_in_alphaDom hd hm aT0 aT1 aU0 aU1 g (P := P)
  have hNewMatch_pres := B.hNewMatch_pres
  change ∀ {k : ℕ} (ℓ : AssembledV hd hm aT0 aT1 aU0 aU1 g P → Fin (d + 1) → ℕ),
    G.ValidLoad ℓ → IsLocallyConstant ℓ → (∀ x, ∑ c : Fin (d + 1), ℓ x c = k) →
    ((k : ℚ) • oneVec (g := g)) = ∑ z : GBox g, ((ℓ (xStar z) (cStar d) : ℚ) • bVec z)
  ·
    intro k ℓ hvalid hlc hperf
    have hDC := colorGraphOfPieces_double_count (assembledSide hd hm aT0 aT1 aU0 aU1 g)
      (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g) MAll hForAll hMAll0 hMAll1 pieces hdisj_dom hdisj_rng hdisj_same
      μV ℓ hvalid hlc hperf
    have hLHS : μV.val ⟨G.sideSet false, G.isClopen_sideSet false⟩ -
        μV.val ⟨G.sideSet true, G.isClopen_sideSet true⟩ = oneVec := hSideDiff_V
    dsimp only [G, assembledG] at hLHS
    dsimp only at hDC
    rw [hLHS] at hDC
    rw [hDC]
    -- Show every piece except `PieceIdx.alphaJ0 cStarClass z` contributes `0`, and `alphaJ0 cStarClass z` contributes `(ℓ (xStar z) (cStar d) : ℚ) • bVec z`!
    have hbase_pres : ∀ (i : BaseIdx d),
        (μV.restrict (MAll (Sum.inl i)).dom.1 (MAll (Sum.inl i)).dom.2).Preserves
          (μV.restrict (MAll (Sum.inl i)).rng.1 (MAll (Sum.inl i)).rng.2) (MAll (Sum.inl i)).equiv := by
      -- Clean helper for `ClopenEmb.matching`:
      have hmatch_pres : ∀ {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
          (e₁ : ClopenEmb A (AssembledV hd hm aT0 aT1 aU0 aU1 g P))
          (e₂ : ClopenEmb C (AssembledV hd hm aT0 aT1 aU0 aU1 g P))
          (μA : ClopenCharge A (ChargeVec g)) (μC : ClopenCharge C (ChargeVec g))
          (h1 : ∀ W, μV.val (e₁.imageClopen W) = μA.val W)
          (h2 : ∀ W, μV.val (e₂.imageClopen W) = μC.val W)
          (U : {S : Set A // IsClopen S}) (V : {S : Set C // IsClopen S})
          (hdj : Disjoint (e₁.imageClopen U).1 (e₂.imageClopen V).1)
          (f : U.1 ≃ₜ V.1)
          (hf : ∀ W : {S : Set A // IsClopen S}, W.1 ⊆ U.1 →
            ∃ W' : {S : Set C // IsClopen S}, W'.1 = Subtype.val '' (f '' (Subtype.val ⁻¹' W.1)) ∧ μC.val W' = μA.val W),
          (μV.restrict (ClopenEmb.matching e₁ e₂ U V hdj f).dom.1 (ClopenEmb.matching e₁ e₂ U V hdj f).dom.2).Preserves
            (μV.restrict (ClopenEmb.matching e₁ e₂ U V hdj f).rng.1 (ClopenEmb.matching e₁ e₂ U V hdj f).rng.2)
            (ClopenEmb.matching e₁ e₂ U V hdj f).equiv := by
        intro A C _ _ e₁ e₂ μA μC h1 h2 U V hdj f hf W
        let W_A : {S : Set A // IsClopen S} :=
          ⟨e₁.toFun ⁻¹' (Subtype.val '' W.1),
            ⟨(e₁.imageClopen U).2.isClosed.isClosedMap_subtypeVal _ W.2.isClosed |>.preimage e₁.cont,
             (e₁.imageClopen U).2.isOpen.isOpenMap_subtypeVal _ W.2.isOpen |>.preimage e₁.cont⟩⟩
        have hWA_sub : W_A.1 ⊆ U.1 := fun a ha => by
          rcases ha with ⟨⟨_, a', ha', rfl⟩, _, hEq⟩
          exact e₁.inj hEq.symm ▸ ha'
        have hWA_img : (e₁.imageClopen W_A).1 = Subtype.val '' W.1 := by
          ext b; constructor
          · rintro ⟨a, ⟨y, hyW, hya⟩, rfl⟩; exact ⟨y, hyW, hya⟩
          · rintro ⟨⟨x, hx⟩, hxW, rfl⟩
            rcases hx with ⟨a, haU, rfl⟩
            exact ⟨a, ⟨⟨e₁.toFun a, ⟨a, haU, rfl⟩⟩, hxW, rfl⟩, rfl⟩
        obtain ⟨W_C, hWC_eq, hWC_val⟩ := hf W_A hWA_sub
        have hWC_img : (e₂.imageClopen W_C).1 =
            Subtype.val '' ((ClopenEmb.matching e₁ e₂ U V hdj f).equiv '' W.1) := by
          ext b
          change b ∈ e₂.toFun '' W_C.1 ↔ _
          rw [hWC_eq]; constructor
          · rintro ⟨c, ⟨y, ⟨x, hxW, rfl⟩, rfl⟩, rfl⟩
            rcases hxW with ⟨w, hwW, hwx⟩
            have h1' : e₁.toFun x.1 ∈ (e₁.imageClopen U).1 := ⟨x.1, x.2, rfl⟩
            have hW1 : (⟨e₁.toFun x.1, h1'⟩ : (e₁.imageClopen U).1) ∈ W.1 := by
              have : (⟨e₁.toFun x.1, h1'⟩ : (e₁.imageClopen U).1) = w := Subtype.ext hwx.symm
              rw [this]; exact hwW
            have happ := ClopenEmb.matching_apply e₁ e₂ U V hdj f x h1'
            exact ⟨(ClopenEmb.matching e₁ e₂ U V hdj f).equiv ⟨e₁.toFun x.1, h1'⟩,
              ⟨⟨e₁.toFun x.1, h1'⟩, hW1, rfl⟩, happ⟩
          · rintro ⟨_, ⟨⟨x, hx⟩, hxW, rfl⟩, rfl⟩
            rcases hx with ⟨a, haU, rfl⟩
            have happ := ClopenEmb.matching_apply e₁ e₂ U V hdj f ⟨a, haU⟩ ⟨a, haU, rfl⟩
            exact ⟨(f ⟨a, haU⟩).1, ⟨f ⟨a, haU⟩, ⟨⟨a, haU⟩, ⟨⟨e₁.toFun a, ⟨a, haU, rfl⟩⟩, hxW, rfl⟩, rfl⟩, rfl⟩, happ.symm⟩
        exact (μV.val_congr hWC_img.symm).trans ((h2 W_C).trans (hWC_val.trans ((h1 W_A).symm.trans (μV.val_congr hWA_img))))
      intro i; cases i with
      | oldT0 c =>
        dsimp only [MAll, baseM, ClopenEmb.matchingOfColor]
        exact hmatch_pres (embT0 ..) (embT0 ..) μT0 μT0 hμV_T0 hμV_T0 _ _ _ _ fun W hW =>
          ⟨⟨(partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c '' W.1,
            ⟨((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c).isClosedMap _ W.2.isClosed,
             ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c).isOpenMap _ W.2.isOpen⟩⟩,
            by ext x; constructor
               · rintro ⟨a, haW, rfl⟩; exact ⟨_, ⟨⟨a, hW haW⟩, haW, rfl⟩, rfl⟩
               · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact ⟨a, haW, rfl⟩,
            hIT0 c W⟩
      | oldT1 c =>
        dsimp only [MAll, baseM, ClopenEmb.matchingOfColor]
        exact hmatch_pres (embT1 ..) (embT1 ..) μT1 μT1 hμV_T1 hμV_T1 _ _ _ _ fun W hW =>
          ⟨⟨(partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c '' W.1,
            ⟨((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c).isClosedMap _ W.2.isClosed,
             ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c).isOpenMap _ W.2.isOpen⟩⟩,
            by ext x; constructor
               · rintro ⟨a, haW, rfl⟩; exact ⟨_, ⟨⟨a, hW haW⟩, haW, rfl⟩, rfl⟩
               · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact ⟨a, haW, rfl⟩,
            hIT1 c W⟩
      | oldU0 c =>
        dsimp only [MAll, baseM, ClopenEmb.matchingOfColor]
        exact hmatch_pres (embU0 ..) (embU0 ..) μU0 μU0 hμV_U0 hμV_U0 _ _ _ _ fun W hW =>
          ⟨⟨(partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c '' W.1,
            ⟨((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c).isClosedMap _ W.2.isClosed,
             ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c).isOpenMap _ W.2.isOpen⟩⟩,
            by ext x; constructor
               · rintro ⟨a, haW, rfl⟩; exact ⟨_, ⟨⟨a, hW haW⟩, haW, rfl⟩, rfl⟩
               · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact ⟨a, haW, rfl⟩,
            hIU0 c W⟩
      | oldU1 c =>
        dsimp only [MAll, baseM, ClopenEmb.matchingOfColor]
        exact hmatch_pres (embU1 ..) (embU1 ..) μU1 μU1 hμV_U1 hμV_U1 _ _ _ _ fun W hW =>
          ⟨⟨(partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c '' W.1,
            ⟨((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c).isClosedMap _ W.2.isClosed,
             ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c).isOpenMap _ W.2.isOpen⟩⟩,
            by ext x; constructor
               · rintro ⟨a, haW, rfl⟩; exact ⟨_, ⟨⟨a, hW haW⟩, haW, rfl⟩, rfl⟩
               · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact ⟨a, haW, rfl⟩,
            hIU1 c W⟩
      | term0 =>
        dsimp only [MAll, baseM]
        exact hmatch_pres (embOld0 ..) (embR1 ..) μTheta0 μTheta0 hμV_Old0 hμV_R1 _ _ _ _ fun W _ =>
          ⟨W, by ext x; constructor
                 · intro hxW; exact ⟨⟨x, trivial⟩, ⟨⟨x, trivial⟩, hxW, rfl⟩, rfl⟩
                 · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact haW, rfl⟩
      | term1 =>
        dsimp only [MAll, baseM]
        exact hmatch_pres (embR0 ..) (embOld1 ..) μTheta1 μTheta1 hμV_R0 hμV_Old1 _ _ _ _ fun W _ =>
          ⟨W, by ext x; constructor
                 · intro hxW; exact ⟨⟨x, trivial⟩, ⟨⟨x, trivial⟩, hxW, rfl⟩, rfl⟩
                 · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact haW, rfl⟩
      | qId =>
        dsimp only [MAll, baseM]
        exact hmatch_pres (embQ0 ..) (embQ1 ..) μQ μQ hμV_Q0 hμV_Q1 _ _ _ _ fun W _ =>
          ⟨W, by ext x; constructor
                 · intro hxW; exact ⟨⟨x, trivial⟩, ⟨⟨x, trivial⟩, hxW, rfl⟩, rfl⟩
                 · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact haW, rfl⟩
      | qRot =>
        dsimp only [MAll, baseM]
        exact hmatch_pres (embQ0 ..) (embQ1 ..) μQ μQ hμV_Q0 hμV_Q1 _ _ _ _ fun W _ =>
          ⟨⟨L_Q '' W.1, ⟨L_Q.isClosedMap _ W.2.isClosed, L_Q.isOpenMap _ W.2.isOpen⟩⟩,
            by ext x; constructor
               · rintro ⟨a, haW, rfl⟩; exact ⟨⟨L_Q a, trivial⟩, ⟨⟨a, trivial⟩, haW, rfl⟩, rfl⟩
               · rintro ⟨_, ⟨⟨a, _⟩, haW, rfl⟩, rfl⟩; exact ⟨a, haW, rfl⟩,
            hPresQ W⟩
    -- Evaluate the sum over `p : PieceIdx d hd g` by restricting to the `alphaJ0 cStarClass z` subset!
    let Sstar : Finset (PieceIdx d hd g) := Finset.univ.image (fun z : GBox g => PieceIdx.alphaJ0 cStarClass z)
    rw [← Finset.sum_subset (Finset.subset_univ Sstar)]
    · rw [Finset.sum_image (fun z₁ _ z₂ _ h => by injection h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hp := hNewMatch_pres (NewIdx.alpha cStarClass z)
      simp only [newChargeDom, newChargeRng, cStarClass, ↓reduceDIte] at hp
      exact piece_integral_diff_of_subPointMass (assembledSide hd hm aT0 aT1 aU0 aU1 g)
        (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g) MAll hForAll hMAll0 hMAll1 pieces hdisj_dom hdisj_rng hdisj_same
        μV ℓ hvalid hlc (PieceIdx.alphaJ0 cStarClass z) (xStar z) (hxStar_mem z) (bVec z) hp
    · intro p _ hpNot
      apply piece_integral_diff_eq_zero_of_preserves_dom (assembledSide hd hm aT0 aT1 aU0 aU1 g)
        (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g) MAll hForAll hMAll0 hMAll1 pieces hdisj_dom hdisj_rng hdisj_same
        μV ℓ hvalid hlc p
      intro U hUsub
      cases p with
      | oldT0 c => exact hbase_pres (BaseIdx.oldT0 c) U
      | oldT1 c => exact hbase_pres (BaseIdx.oldT1 c) U
      | oldU0 c => exact hbase_pres (BaseIdx.oldU0 c) U
      | oldU1 c => exact hbase_pres (BaseIdx.oldU1 c) U
      | term0 c => exact hbase_pres BaseIdx.term0 U
      | term1 c => exact hbase_pres BaseIdx.term1 U
      | qId => exact hbase_pres BaseIdx.qId U
      | qRot => exact hbase_pres BaseIdx.qRot U
      | rj0 k c z => exact hNewMatch_pres (NewIdx.rj0 k c z) U
      | rj1 k c z => exact hNewMatch_pres (NewIdx.rj1 k c z) U
      | qExtra k => exact hNewMatch_pres (NewIdx.qExtra k) U
      | beta => exact hNewMatch_pres NewIdx.beta U
      | gamma => exact hNewMatch_pres NewIdx.gamma U
      | alphaJ0 c z =>
        have hne : c ≠ Assembly.cStarClass hd := fun hc =>
          hpNot (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, by rw [hc]⟩)
        have hp := hNewMatch_pres (NewIdx.alpha c z) U
        dsimp only [newChargeDom, newChargeRng] at hp
        split_ifs at hp with hc
        · exact (hne hc).elim
        · exact hp
      | alphaR0 c =>
        have hp := hNewMatch_pres (NewIdx.alpha c (visBoxZero g)) U
        dsimp only [newChargeDom, newChargeRng] at hp
        split_ifs at hp with hc
        · have hnot : (⟨xStarPt hd hm aT0 aT1 aU0 aU1 g (visBoxZero g), hc ▸ hxStar_in_alphaDom (visBoxZero g)⟩ :
              (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c (visBoxZero g))).1) ∉ U.1 := fun hmem => by
            have h1 : xStarPt hd hm aT0 aT1 aU0 aU1 g (visBoxZero g) ∈
                ((embR0 ..).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 :=
              hUsub ⟨_, hmem, rfl⟩
            rcases h1 with ⟨_, _, h⟩; cases h
          have hsp := ClopenCharge.subPointMass_apply
            (B.C.μV.restrict (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c (visBoxZero g))).1
              (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c (visBoxZero g))).2)
            ⟨xStarPt hd hm aT0 aT1 aU0 aU1 g (visBoxZero g), hc ▸ hxStar_in_alphaDom (visBoxZero g)⟩
            (bVec (visBoxZero g)) U
          exact hp.trans (hsp.trans (by split_ifs with h; exact (hnot h).elim; rfl))
        · exact hp


end ConcreteAssemblyProof
end Assembly
end Paper3
