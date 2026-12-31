import Paper3.AssemblyReg1

/-!
# Paper 3, §7.3: Explicit edge actions and minimality of `assembledG` (`assembled_minimal`)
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

/-! #### Step 7–8: Edge actions, `Minimal`, `¬ HasInvariantProb` -/

theorem assembled_term0_edge (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t ∈ G.active (theta0Color hd hm aT0 aT1 aU0 aU1 g t) ∧
    G.turn (theta0Color hd hm aT0 aT1 aU0 aU1 g t) ((embOld0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t) =
      (embR1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t := by
  let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
  have hdom : (embOld0 ..).toFun t ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term0 c₀)).dom.1 := ⟨t, rfl, rfl⟩
  refine ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.term0 c₀, rfl, Or.inl hdom⟩, ?_⟩
  exact (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term0 c₀) hdom).trans
    (ClopenEmb.matching_apply (embOld0 ..) (embR1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
      (B.MAll (Sum.inl BaseIdx.term0)).disj (Homeomorph.refl _) ⟨t, trivial⟩ ⟨t, trivial, rfl⟩)

theorem assembled_term1_edge (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (t : Theta1 hd hm aT0 aT1 aU0 aU1 g) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embR0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t ∈ G.active (theta1Color hd hm aT0 aT1 aU0 aU1 g t) ∧
    G.turn (theta1Color hd hm aT0 aT1 aU0 aU1 g t) ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t) =
      (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t := by
  let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
  have hdom : (embR0 ..).toFun t ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term1 c₀)).dom.1 := ⟨t, rfl, rfl⟩
  refine ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.term1 c₀, rfl, Or.inl hdom⟩, ?_⟩
  exact (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.term1 c₀) hdom).trans
    (ClopenEmb.matching_apply (embR0 ..) (embOld1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
      (B.MAll (Sum.inl BaseIdx.term1)).disj (Homeomorph.refl _) ⟨t, trivial⟩ ⟨t, trivial, rfl⟩)

theorem assembled_qId_edge (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (q : B.C.P) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q ∈ G.active ⟨0, by omega⟩ ∧
    G.turn ⟨0, by omega⟩ ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q) =
      (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q := by
  have hdom : (embQ0 ..).toFun q ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B PieceIdx.qId).dom.1 := ⟨q, trivial, rfl⟩
  refine ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.qId, rfl, Or.inl hdom⟩, ?_⟩
  exact (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B PieceIdx.qId hdom).trans
    (ClopenEmb.matching_apply (embQ0 ..) (embQ1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
      (B.MAll (Sum.inl BaseIdx.qId)).disj (Homeomorph.refl _) ⟨q, trivial⟩ ⟨q, trivial, rfl⟩)

theorem assembled_qRot_edge (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (q : B.C.P) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q ∈ G.active ⟨1, by omega⟩ ∧
    G.turn ⟨1, by omega⟩ ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q) =
      (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun (B.C.L_Q q) := by
  have hdom : (embQ0 ..).toFun q ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B PieceIdx.qRot).dom.1 := ⟨q, trivial, rfl⟩
  refine ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.qRot, rfl, Or.inl hdom⟩, ?_⟩
  exact (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B PieceIdx.qRot hdom).trans
    (ClopenEmb.matching_apply (embQ0 ..) (embQ1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
      (B.MAll (Sum.inl BaseIdx.qRot)).disj _ ⟨q, trivial⟩ ⟨q, trivial, rfl⟩)

theorem assembled_beta_edge (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (q : B.C.P) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q ∈ G.active (cThree d hd) ∧
    G.turn (cThree d hd) ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun q) =
      ((B.newMatch NewIdx.beta).equiv ⟨(embQ0 ..).toFun q, ⟨q, rfl⟩⟩).1 := by
  have hdom : (embQ0 ..).toFun q ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B PieceIdx.beta).dom.1 := ⟨q, rfl⟩
  exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.beta, rfl, Or.inl hdom⟩,
    assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B PieceIdx.beta hdom⟩

theorem assembled_gamma_edge (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embJ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t ∈ G.active (cThree d hd) ∧
    G.turn (cThree d hd) ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun t) =
      ((B.newMatch NewIdx.gamma).equiv ⟨(embJ0 ..).toFun t, ⟨t, rfl⟩⟩).1 := by
  have hdom : (embJ0 ..).toFun t ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B PieceIdx.gamma).dom.1 := ⟨t, rfl⟩
  exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.gamma, rfl, Or.inl hdom⟩,
    assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B PieceIdx.gamma hdom⟩

theorem assembled_oldT0_turn (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (x : SpT0 hd hm aT0 aT1 g) (c : Fin (d + 1))
    (hx : x ∈ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active c) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embT0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x ∈ G.active c ∧
    G.turn c ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x) =
      (embT0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun
        ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c x) := by
  cases hs : (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.side x with
  | false =>
    have hdom : (embT0 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT0 c)).dom.1 := ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldT0 c, rfl, Or.inl hdom⟩,
      (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT0 c) hdom).trans
        (ClopenEmb.matchingOfColor_apply (embT0 ..) _ c x ⟨hx, hs⟩ hdom)⟩
  | true =>
    have hrng : (embT0 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT0 c)).rng.1 := by
      rw [assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT0 c) rfl]; exact ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldT0 c, rfl, Or.inr hrng⟩,
      (assembledG_turn_rng hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT0 c) hrng).trans
        (ClopenEmb.matchingOfColor_symm_apply (embT0 ..) _ c x ⟨hx, hs⟩ ⟨x, ⟨hx, hs⟩, rfl⟩)⟩

theorem assembled_oldT1_turn (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (x : SpT1 hd hm aT0 aT1 g) (c : Fin (d + 1))
    (hx : x ∈ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active c) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embT1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x ∈ G.active c ∧
    G.turn c ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x) =
      (embT1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun
        ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c x) := by
  cases hs : (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.side x with
  | false =>
    have hdom : (embT1 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT1 c)).dom.1 := ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldT1 c, rfl, Or.inl hdom⟩,
      (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT1 c) hdom).trans
        (ClopenEmb.matchingOfColor_apply (embT1 ..) _ c x ⟨hx, hs⟩ hdom)⟩
  | true =>
    have hrng : (embT1 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT1 c)).rng.1 := by
      rw [assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT1 c) rfl]; exact ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldT1 c, rfl, Or.inr hrng⟩,
      (assembledG_turn_rng hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldT1 c) hrng).trans
        (ClopenEmb.matchingOfColor_symm_apply (embT1 ..) _ c x ⟨hx, hs⟩ ⟨x, ⟨hx, hs⟩, rfl⟩)⟩

theorem assembled_oldU0_turn (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (x : SpU0 hd hm aU0 aU1 g) (c : Fin (d + 1))
    (hx : x ∈ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active c) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embU0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x ∈ G.active c ∧
    G.turn c ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x) =
      (embU0 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun
        ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c x) := by
  cases hs : (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.side x with
  | false =>
    have hdom : (embU0 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU0 c)).dom.1 := ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldU0 c, rfl, Or.inl hdom⟩,
      (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU0 c) hdom).trans
        (ClopenEmb.matchingOfColor_apply (embU0 ..) _ c x ⟨hx, hs⟩ hdom)⟩
  | true =>
    have hrng : (embU0 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU0 c)).rng.1 := by
      rw [assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU0 c) rfl]; exact ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldU0 c, rfl, Or.inr hrng⟩,
      (assembledG_turn_rng hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU0 c) hrng).trans
        (ClopenEmb.matchingOfColor_symm_apply (embU0 ..) _ c x ⟨hx, hs⟩ ⟨x, ⟨hx, hs⟩, rfl⟩)⟩

theorem assembled_oldU1_turn (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g)
    (x : SpU1 hd hm aU0 aU1 g) (c : Fin (d + 1))
    (hx : x ∈ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active c) :
    let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
    (embU1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x ∈ G.active c ∧
    G.turn c ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun x) =
      (embU1 hd hm aT0 aT1 aU0 aU1 g (P := B.C.P)).toFun
        ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c x) := by
  cases hs : (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.side x with
  | false =>
    have hdom : (embU1 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU1 c)).dom.1 := ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldU1 c, rfl, Or.inl hdom⟩,
      (assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU1 c) hdom).trans
        (ClopenEmb.matchingOfColor_apply (embU1 ..) _ c x ⟨hx, hs⟩ hdom)⟩
  | true =>
    have hrng : (embU1 ..).toFun x ∈ (assembledPieces hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU1 c)).rng.1 := by
      rw [assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU1 c) rfl]; exact ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.oldU1 c, rfl, Or.inr hrng⟩,
      (assembledG_turn_rng hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.oldU1 c) hrng).trans
        (ClopenEmb.matchingOfColor_symm_apply (embU1 ..) _ c x ⟨hx, hs⟩ ⟨x, ⟨hx, hs⟩, rfl⟩)⟩

theorem assembled_minimal (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    (assembledG hd hm aT0 aT1 aU0 aU1 g B).Minimal := by
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  let L_Q := B.C.L_Q
  let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  let newMatch := B.newMatch
  have hrng_full := assembledPieces_rng_full hd hm aT0 aT1 aU0 aU1 g B
  have hMinQ := B.C.hMinQ
  have hterm0_edge := assembled_term0_edge hd hm aT0 aT1 aU0 aU1 g B
  have hterm1_edge := assembled_term1_edge hd hm aT0 aT1 aU0 aU1 g B
  have hqId_edge := assembled_qId_edge hd hm aT0 aT1 aU0 aU1 g B
  have hqRot_edge := assembled_qRot_edge hd hm aT0 aT1 aU0 aU1 g B
  have hgamma_edge := assembled_gamma_edge hd hm aT0 aT1 aU0 aU1 g B
  have holdT0_turn := assembled_oldT0_turn hd hm aT0 aT1 aU0 aU1 g B
  have holdT1_turn := assembled_oldT1_turn hd hm aT0 aT1 aU0 aU1 g B
  have holdU0_turn := assembled_oldU0_turn hd hm aT0 aT1 aU0 aU1 g B
  have holdU1_turn := assembled_oldU1_turn hd hm aT0 aT1 aU0 aU1 g B
  change G.Minimal
  ·
    -- Helper: every vertex `v` is reachable from some `embQ0 q`!
    have hreach_Q0 : ∀ v : AssembledV hd hm aT0 aT1 aU0 aU1 g P,
        ∃ q : P, G.toSimpleGraph.Reachable v ((embQ0 hd hm aT0 aT1 aU0 aU1 g).toFun q) := by
      have hR1 : ∀ t : Theta0 hd hm aT0 aT1 aU0 aU1 g,
          ∃ q : P, G.toSimpleGraph.Reachable ((embR1 ..).toFun t) ((embQ0 ..).toFun q) := fun t => by
        let qv := (newMatch NewIdx.beta).equiv.symm ⟨(embR1 ..).toFun t, Or.inl ⟨t, rfl⟩⟩
        rcases qv.2 with ⟨q, hq⟩
        refine ⟨q, SimpleGraph.Adj.reachable ⟨cThree d hd, ?_, ?_⟩⟩
        · have hrng : (embR1 ..).toFun t ∈ (pieces PieceIdx.beta).rng.1 := by
            rw [hrng_full PieceIdx.beta rfl]; exact Or.inl ⟨t, rfl⟩
          exact (colorGraphOfPieces_active_iff ..).mpr ⟨PieceIdx.beta, rfl, Or.inr hrng⟩
        · have hrng : (embR1 ..).toFun t ∈ (pieces PieceIdx.beta).rng.1 := by
            rw [hrng_full PieceIdx.beta rfl]; exact Or.inl ⟨t, rfl⟩
          exact (assembledG_turn_rng hd hm aT0 aT1 aU0 aU1 g B PieceIdx.beta hrng).trans hq.symm
      have hJ1 : ∀ t : Theta1 hd hm aT0 aT1 aU0 aU1 g,
          ∃ q : P, G.toSimpleGraph.Reachable ((embJ1 ..).toFun t) ((embQ0 ..).toFun q) := fun t => by
        let qv := (newMatch NewIdx.beta).equiv.symm ⟨(embJ1 ..).toFun t, Or.inr ⟨t, rfl⟩⟩
        rcases qv.2 with ⟨q, hq⟩
        refine ⟨q, SimpleGraph.Adj.reachable ⟨cThree d hd, ?_, ?_⟩⟩
        · have hrng : (embJ1 ..).toFun t ∈ (pieces PieceIdx.beta).rng.1 := by
            rw [hrng_full PieceIdx.beta rfl]; exact Or.inr ⟨t, rfl⟩
          exact (colorGraphOfPieces_active_iff ..).mpr ⟨PieceIdx.beta, rfl, Or.inr hrng⟩
        · have hrng : (embJ1 ..).toFun t ∈ (pieces PieceIdx.beta).rng.1 := by
            rw [hrng_full PieceIdx.beta rfl]; exact Or.inr ⟨t, rfl⟩
          exact (assembledG_turn_rng hd hm aT0 aT1 aU0 aU1 g B PieceIdx.beta hrng).trans hq.symm
      have hR0 : ∀ t : Theta1 hd hm aT0 aT1 aU0 aU1 g,
          ∃ q : P, G.toSimpleGraph.Reachable ((embR0 ..).toFun t) ((embQ0 ..).toFun q) := fun t => by
        let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩
        have hdom : (embR0 ..).toFun t ∈ (pieces (PieceIdx.alphaR0 c₀)).dom.1 := ⟨t, rfl, rfl⟩
        have hadj : G.toSimpleGraph.Adj ((embR0 ..).toFun t)
            (((newMatch (NewIdx.alpha c₀ (visBoxZero g))).equiv ⟨(embR0 ..).toFun t, (pieces (PieceIdx.alphaR0 c₀)).sub_dom hdom⟩).1) :=
          ⟨palettePerm hd c₀.1 ⟨0, by omega⟩,
            (colorGraphOfPieces_active_iff ..).mpr ⟨PieceIdx.alphaR0 c₀, rfl, Or.inl hdom⟩,
            assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.alphaR0 c₀) hdom⟩
        rcases ((newMatch (NewIdx.alpha c₀ (visBoxZero g))).equiv ⟨(embR0 ..).toFun t, (pieces (PieceIdx.alphaR0 c₀)).sub_dom hdom⟩).2 with ⟨t', _, ht'⟩
        obtain ⟨q, hq⟩ := hJ1 t'
        exact ⟨q, hadj.reachable.trans (ht' ▸ hq)⟩
      have hQ1 : ∀ q : P, G.toSimpleGraph.Reachable ((embQ1 ..).toFun q) ((embQ0 ..).toFun q) := fun q =>
        (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨⟨0, by omega⟩, (hqId_edge q).1, (hqId_edge q).2⟩).symm
      have hJ0 : ∀ t : Theta0 hd hm aT0 aT1 aU0 aU1 g,
          ∃ q : P, G.toSimpleGraph.Reachable ((embJ0 ..).toFun t) ((embQ0 ..).toFun q) := fun t => by
        have hadj : G.toSimpleGraph.Adj ((embJ0 ..).toFun t) (((newMatch NewIdx.gamma).equiv ⟨(embJ0 ..).toFun t, ⟨t, rfl⟩⟩).1) :=
          ⟨cThree d hd, (hgamma_edge t).1, (hgamma_edge t).2⟩
        rcases ((newMatch NewIdx.gamma).equiv ⟨(embJ0 ..).toFun t, ⟨t, rfl⟩⟩).2 with ⟨q, hq⟩
        exact ⟨q, hadj.reachable.trans (hq ▸ hQ1 q)⟩
      -- Old-walk reachability helper:
      have hliftT0 : ∀ (w : List (Fin (d + 1))) (x : SpT0 hd hm aT0 aT1 g),
          colorWalkValid (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph w x →
          G.toSimpleGraph.Reachable ((embT0 ..).toFun x)
            ((embT0 ..).toFun (colorWalkEnd (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph w x)) := by
        intro w; induction w with
        | nil => intro x _; exact SimpleGraph.Reachable.refl _
        | cons c rest ih =>
          intro x ⟨hact, hrest⟩
          exact (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨c, (holdT0_turn x c hact).1, (holdT0_turn x c hact).2⟩).trans (ih _ hrest)
      have hliftT1 : ∀ (w : List (Fin (d + 1))) (x : SpT1 hd hm aT0 aT1 g),
          colorWalkValid (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph w x →
          G.toSimpleGraph.Reachable ((embT1 ..).toFun x)
            ((embT1 ..).toFun (colorWalkEnd (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph w x)) := by
        intro w; induction w with
        | nil => intro x _; exact SimpleGraph.Reachable.refl _
        | cons c rest ih =>
          intro x ⟨hact, hrest⟩
          exact (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨c, (holdT1_turn x c hact).1, (holdT1_turn x c hact).2⟩).trans (ih _ hrest)
      have hliftU0 : ∀ (w : List (Fin (d + 1))) (x : SpU0 hd hm aU0 aU1 g),
          colorWalkValid (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph w x →
          G.toSimpleGraph.Reachable ((embU0 ..).toFun x)
            ((embU0 ..).toFun (colorWalkEnd (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph w x)) := by
        intro w; induction w with
        | nil => intro x _; exact SimpleGraph.Reachable.refl _
        | cons c rest ih =>
          intro x ⟨hact, hrest⟩
          exact (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨c, (holdU0_turn x c hact).1, (holdU0_turn x c hact).2⟩).trans (ih _ hrest)
      have hliftU1 : ∀ (w : List (Fin (d + 1))) (x : SpU1 hd hm aU0 aU1 g),
          colorWalkValid (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph w x →
          G.toSimpleGraph.Reachable ((embU1 ..).toFun x)
            ((embU1 ..).toFun (colorWalkEnd (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph w x)) := by
        intro w; induction w with
        | nil => intro x _; exact SimpleGraph.Reachable.refl _
        | cons c rest ih =>
          intro x ⟨hact, hrest⟩
          exact (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨c, (holdU1_turn x c hact).1, (holdU1_turn x c hact).2⟩).trans (ih _ hrest)
      intro v
      rcases v with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1))
      · obtain ⟨w, hval, htm⟩ := exists_forward_path_T hd hm aT0 aT1 g xT0
        let t : Theta0 hd hm aT0 aT1 aU0 aU1 g := Sum.inl ⟨_, htm⟩
        obtain ⟨q, hq⟩ := hR1 t
        have ht_adj : G.toSimpleGraph.Adj ((embOld0 ..).toFun t) ((embR1 ..).toFun t) :=
          ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (hterm0_edge t).1, (hterm0_edge t).2⟩
        exact ⟨q, ((hliftT0 w xT0 hval).trans ht_adj.reachable).trans hq⟩
      · obtain ⟨w, hval, htm⟩ := exists_forward_path_T hd hm aT0 aT1 g xT1
        let t : Theta1 hd hm aT0 aT1 aU0 aU1 g := Sum.inl ⟨_, htm⟩
        obtain ⟨q, hq⟩ := hR0 t
        have ht_adj : G.toSimpleGraph.Adj ((embR0 ..).toFun t) ((embOld1 ..).toFun t) :=
          ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (hterm1_edge t).1, (hterm1_edge t).2⟩
        exact ⟨q, ((hliftT1 w xT1 hval).trans ht_adj.reachable.symm).trans hq⟩
      · obtain ⟨w, hval, htm⟩ := exists_forward_path_U hd hm aU0 aU1 g xU0
        let t : Theta0 hd hm aT0 aT1 aU0 aU1 g := Sum.inr ⟨_, htm⟩
        obtain ⟨q, hq⟩ := hR1 t
        have ht_adj : G.toSimpleGraph.Adj ((embOld0 ..).toFun t) ((embR1 ..).toFun t) :=
          ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (hterm0_edge t).1, (hterm0_edge t).2⟩
        exact ⟨q, ((hliftU0 w xU0 hval).trans ht_adj.reachable).trans hq⟩
      · obtain ⟨w, hval, htm⟩ := exists_forward_path_U hd hm aU0 aU1 g xU1
        let t : Theta1 hd hm aT0 aT1 aU0 aU1 g := Sum.inr ⟨_, htm⟩
        obtain ⟨q, hq⟩ := hR0 t
        have ht_adj : G.toSimpleGraph.Adj ((embR0 ..).toFun t) ((embOld1 ..).toFun t) :=
          ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (hterm1_edge t).1, (hterm1_edge t).2⟩
        exact ⟨q, ((hliftU1 w xU1 hval).trans ht_adj.reachable.symm).trans hq⟩
      · exact hR1 tR1
      · exact hR0 tR0
      · exact hJ0 tJ0
      · exact hJ1 tJ1
      · exact ⟨q0, SimpleGraph.Reachable.refl _⟩
      · exact ⟨q1, hQ1 q1⟩
    -- `L_Q`-orbit on `Q₀` is reachable via `qRot` + `qId`!
    have hL_reach : ∀ (q : P) (n : ℕ),
        G.toSimpleGraph.Reachable ((embQ0 ..).toFun q) ((embQ0 ..).toFun (L_Q^[n] q)) ∧
        G.toSimpleGraph.Reachable ((embQ0 ..).toFun q) ((embQ0 ..).toFun (L_Q.symm^[n] q)) := by
      have hstep1 : ∀ p : P, G.toSimpleGraph.Reachable ((embQ0 ..).toFun p) ((embQ0 ..).toFun (L_Q p)) := fun p =>
        (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨⟨1, by omega⟩, (hqRot_edge p).1, (hqRot_edge p).2⟩).trans
          (SimpleGraph.Adj.reachable (G := G.toSimpleGraph) ⟨⟨0, by omega⟩, (hqId_edge (L_Q p)).1, (hqId_edge (L_Q p)).2⟩).symm
      intro q n; induction n with
      | zero => exact ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩
      | succ n ih =>
        refine ⟨ih.1.trans (by rw [Function.iterate_succ_apply']; exact hstep1 _),
          ih.2.trans (by rw [Function.iterate_succ_apply']; exact (hstep1 (L_Q.symm (L_Q.symm^[n] q))).symm |> fun h => by simpa using h)⟩
    -- Closure of `Reachable x` is invariant under every active `G.turn c`!
    have hclos_turn : ∀ (x y : AssembledV hd hm aT0 aT1 aU0 aU1 g P) (c : Fin (d + 1)),
        y ∈ closure {z | G.toSimpleGraph.Reachable x z} → y ∈ G.active c →
        G.turn c y ∈ closure {z | G.toSimpleGraph.Reachable x z} := by
      intro x y c hy hact
      rw [mem_closure_iff] at hy ⊢
      intro U hUopen hUy
      let V : Set _ := G.active c ∩ (G.turn c ⁻¹' U)
      have hVopen : IsOpen V := (G.active_clopen c).isOpen.inter (hUopen.preimage (G.turn c).continuous)
      obtain ⟨z, ⟨hzA, hzU⟩, hxz⟩ := hy V hVopen ⟨hact, hUy⟩
      exact ⟨G.turn c z, hzU, hxz.trans (SimpleGraph.Adj.reachable ⟨c, hzA, rfl⟩)⟩
    have hclos_walk : ∀ (x : AssembledV hd hm aT0 aT1 aU0 aU1 g P) (w : List (Fin (d + 1))) (y : AssembledV hd hm aT0 aT1 aU0 aU1 g P),
        y ∈ closure {z | G.toSimpleGraph.Reachable x z} → colorWalkValid G w y →
        colorWalkEnd G w y ∈ closure {z | G.toSimpleGraph.Reachable x z} := by
      intro x w; induction w with
      | nil => intro y hy _; exact hy
      | cons c rest ih => intro y hy ⟨hact, hrest⟩; exact ih _ (hclos_turn x y c hy hact) hrest
    intro x y
    -- Show `y ∈ closure {z | Reachable x z}` by connecting `x → qx ∈ Q₀`, density of `Q₀` orbit, and reversing `y → qy ∈ Q₀`!
    obtain ⟨qx, hqx⟩ := hreach_Q0 x
    obtain ⟨qy, hqy⟩ := hreach_Q0 y
    have hqy_in : (embQ0 hd hm aT0 aT1 aU0 aU1 g).toFun qy ∈ closure {z | G.toSimpleGraph.Reachable x z} := by
      rw [mem_closure_iff]
      intro U hUopen hUqy
      let Up : Set P := (embQ0 hd hm aT0 aT1 aU0 aU1 g).toFun ⁻¹' U
      have hUp_open : IsOpen Up := hUopen.preimage (embQ0 ..).cont
      obtain ⟨n, hLn | hSn⟩ := hMinQ qx Up hUp_open ⟨qy, hUqy⟩
      · exact ⟨(embQ0 ..).toFun (L_Q^[n] qx), hLn, hqx.trans (hL_reach qx n).1⟩
      · exact ⟨(embQ0 ..).toFun (L_Q.symm^[n] qx), hSn, hqx.trans (hL_reach qx n).2⟩
    obtain ⟨w, hval, hend⟩ := exists_colorWalk_of_reachable hqy.symm
    exact hend ▸ hclos_walk x w _ hqy_in hval


end ConcreteAssemblyProof
end Assembly
end Paper3
