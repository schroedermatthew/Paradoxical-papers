import Paper3.AssemblyBaseAcyclic

/-!
# Paper 3, §7: `AssembledForest` structure, palette helpers, forward terminal paths, and new matching domains
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

/-! ### 5. Exported §7 Assembled Forest bundle (`AssembledForest`) and existence proof -/

/-- Complete §7 assembled forest package for `(d, m, aT0, aT1, aU0, aU1, g)`, exposing the
`ColorGraph`, all topological/dynamical/measure properties (§7.1–§7.3), the §8.2 double-counting
identity, and exact edge/routing accessors for §§8.1–8.4! -/
structure AssembledForest {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (aT0 aT1 aU0 aU1 g : Fin d → ℕ) where
  P : Type
  [topP : TopologicalSpace P]
  hPC : IsCantor P
  L_Q : P ≃ₜ P
  G : ColorGraph (AssembledV hd hm aT0 aT1 aU0 aU1 g P) (Fin (d + 1))
  hSide : G.side = assembledSide hd hm aT0 aT1 aU0 aU1 g
  hCantor : IsCantor (AssembledV hd hm aT0 aT1 aU0 aU1 g P)
  hForest : G.IsForest
  hRegular : G.Regular d
  hMinimal : G.Minimal
  hNoProb : ¬ G.HasInvariantProb
  xStar : GBox g → AssembledV hd hm aT0 aT1 aU0 aU1 g P
  hDoubleCount : ∀ {k : ℕ} (ℓ : AssembledV hd hm aT0 aT1 aU0 aU1 g P → Fin (d + 1) → ℕ),
    G.ValidLoad ℓ → IsLocallyConstant ℓ → (∀ x, ∑ c : Fin (d + 1), ℓ x c = k) →
    ((k : ℚ) • oneVec (g := g)) = ∑ z : GBox g, ((ℓ (xStar z) (cStar d) : ℚ) • bVec z)
  -- Concrete new homeomorphisms for §8.1–§8.4 routing & generator loads:
  rj0_first : ∀ (c : ColClass d hd) (z : GBox g),
    ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1 ≃ₜ
    ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
  rj1_first : ∀ (c : ColClass d hd) (z : GBox g),
    ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)).1 ≃ₜ
    ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)).1
  betaHomeo :
    ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 ≃ₜ
    ↥(((embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 ∪
      ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1)
  gammaHomeo :
    ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1 ≃ₜ
    ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).rangeClopen).1
  alphaHomeo : ∀ (c : ColClass d hd) (z : GBox g),
    ↥(if z = visBoxZero g then
        ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
        ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
      else ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1) ≃ₜ
    ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)).1
  -- Exact action of `G.active` and `G.turn` on every part of `AssembledV`!
  oldT0_active : ∀ (x : SpT0 hd hm aT0 aT1 g) (c : Fin (d + 1)),
    (embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x ∈ G.active c ↔
      x ∈ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active c ∨
      ∃ hx : x ∈ termSetT hd hm aT0 aT1 g false, theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨x, hx⟩) = c
  oldT0_turn_old : ∀ (x : SpT0 hd hm aT0 aT1 g) (c : Fin (d + 1)),
    x ∈ (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.active c →
    G.turn c ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x) =
      (embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun
        ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c x)
  oldT1_active : ∀ (x : SpT1 hd hm aT0 aT1 g) (c : Fin (d + 1)),
    (embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x ∈ G.active c ↔
      x ∈ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active c ∨
      ∃ hx : x ∈ termSetT hd hm aT0 aT1 g true, theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨x, hx⟩) = c
  oldT1_turn_old : ∀ (x : SpT1 hd hm aT0 aT1 g) (c : Fin (d + 1)),
    x ∈ (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.active c →
    G.turn c ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x) =
      (embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun
        ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c x)
  oldU0_active : ∀ (x : SpU0 hd hm aU0 aU1 g) (c : Fin (d + 1)),
    (embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x ∈ G.active c ↔
      x ∈ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active c ∨
      ∃ hx : x ∈ termSetU hd hm aU0 aU1 g false, theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨x, hx⟩) = c
  oldU0_turn_old : ∀ (x : SpU0 hd hm aU0 aU1 g) (c : Fin (d + 1)),
    x ∈ (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.active c →
    G.turn c ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x) =
      (embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun
        ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c x)
  oldU1_active : ∀ (x : SpU1 hd hm aU0 aU1 g) (c : Fin (d + 1)),
    (embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x ∈ G.active c ↔
      x ∈ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active c ∨
      ∃ hx : x ∈ termSetU hd hm aU0 aU1 g true, theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨x, hx⟩) = c
  oldU1_turn_old : ∀ (x : SpU1 hd hm aU0 aU1 g) (c : Fin (d + 1)),
    x ∈ (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.active c →
    G.turn c ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun x) =
      (embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun
        ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c x)
  term0_edge : ∀ t : Theta0 hd hm aT0 aT1 aU0 aU1 g,
    (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∈ G.active (theta0Color hd hm aT0 aT1 aU0 aU1 g t) ∧
    G.turn (theta0Color hd hm aT0 aT1 aU0 aU1 g t) ((embOld0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t) =
      (embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t
  term1_edge : ∀ t : Theta1 hd hm aT0 aT1 aU0 aU1 g,
    (embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∈ G.active (theta1Color hd hm aT0 aT1 aU0 aU1 g t) ∧
    G.turn (theta1Color hd hm aT0 aT1 aU0 aU1 g t) ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t) =
      (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t
  qId_edge : ∀ q : P,
    (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q ∈ G.active ⟨0, by omega⟩ ∧
    G.turn ⟨0, by omega⟩ ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q) =
      (embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q
  beta_edge : ∀ q : P,
    (embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q ∈ G.active (cThree d hd) ∧
    G.turn (cThree d hd) ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q) =
      (betaHomeo ⟨(embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun q, ⟨q, rfl⟩⟩).1
  gamma_edge : ∀ t : Theta0 hd hm aT0 aT1 aU0 aU1 g,
    (embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t ∈ G.active (cThree d hd) ∧
    G.turn (cThree d hd) ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t) =
      (gammaHomeo ⟨(embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).toFun t, ⟨t, rfl⟩⟩).1
  rj0_first_edge : ∀ (c : ColClass d hd) (z : GBox g) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g P)
    (hx : x ∈ ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1),
    x ∈ G.active (palettePerm hd c.1 ⟨3, by omega⟩) ∧
    G.turn (palettePerm hd c.1 ⟨3, by omega⟩) x = (rj0_first c z ⟨x, hx⟩).1
  rj1_first_edge : ∀ (c : ColClass d hd) (z : GBox g) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g P)
    (hx : x ∈ ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)).1),
    x ∈ G.active (palettePerm hd c.1 ⟨3, by omega⟩) ∧
    G.turn (palettePerm hd c.1 ⟨3, by omega⟩) x = (rj1_first c z ⟨x, hx⟩).1
  alphaJ0_edge : ∀ (c : ColClass d hd) (z : GBox g) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g P)
    (hx : x ∈ ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1),
    x ∈ G.active c.1 ∧
    G.turn c.1 x = (alphaHomeo c z ⟨x, by split_ifs; exact Or.inr hx; exact hx⟩).1
  alphaR0_edge : ∀ (c : ColClass d hd) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g P)
    (hx : x ∈ ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1),
    x ∈ G.active (palettePerm hd c.1 ⟨0, by omega⟩) ∧
    G.turn (palettePerm hd c.1 ⟨0, by omega⟩) x =
      (alphaHomeo c (visBoxZero g) ⟨x, by simp [hx]⟩).1

attribute [instance] AssembledForest.topP

theorem hpp_ne_one {d : ℕ} {hd : 3 ≤ d} (c : ColClass d hd) (k : Fin (d - 2)) :
    palettePerm hd c.1 ⟨k.1 + 3, by omega⟩ ≠ c.1 := fun h => by
  have h1 : palettePerm hd c.1 ⟨k.1 + 3, by omega⟩ = palettePerm hd c.1 ⟨1, by omega⟩ :=
    h.trans (palettePerm_one hd c.1).symm
  have := Fin.ext_iff.mp ((palettePerm hd c.1).injective h1)
  dsimp only at this; omega

theorem hpp_ne_zero {d : ℕ} {hd : 3 ≤ d} (c : ColClass d hd) (k : Fin (d - 2)) :
    palettePerm hd c.1 ⟨k.1 + 3, by omega⟩ ≠ palettePerm hd c.1 ⟨0, by omega⟩ := fun h => by
  have := Fin.ext_iff.mp ((palettePerm hd c.1).injective h)
  dsimp only at this; omega

theorem hpp_zero_ne_one {d : ℕ} {hd : 3 ≤ d} (c : ColClass d hd) :
    palettePerm hd c.1 ⟨0, by omega⟩ ≠ c.1 := fun h => by
  have h1 : palettePerm hd c.1 ⟨0, by omega⟩ = palettePerm hd c.1 ⟨1, by omega⟩ :=
    h.trans (palettePerm_one hd c.1).symm
  have := Fin.ext_iff.mp ((palettePerm hd c.1).injective h1)
  dsimp only at this; omega

theorem hpp_ne_three {d : ℕ} {hd : 3 ≤ d} (c : ColClass d hd) (k : Fin (d - 2)) :
    palettePerm hd c.1 ⟨k.1 + 3, by omega⟩ ≠ cThree d hd := fun h => by
  have h1 : palettePerm hd c.1 ⟨k.1 + 3, by omega⟩ = palettePerm hd c.1 (cThree d hd) :=
    h.trans (palettePerm_cThree hd c.2).symm
  have := Fin.ext_iff.mp ((palettePerm hd c.1).injective h1)
  simp only [cThree] at this; omega

theorem hpp_zero_ne_three {d : ℕ} {hd : 3 ≤ d} (c : ColClass d hd) :
    palettePerm hd c.1 ⟨0, by omega⟩ ≠ cThree d hd := fun h => by
  have h1 : palettePerm hd c.1 ⟨0, by omega⟩ = palettePerm hd c.1 (cThree d hd) :=
    h.trans (palettePerm_cThree hd c.2).symm
  have := Fin.ext_iff.mp ((palettePerm hd c.1).injective h1)
  simp only [cThree] at this; omega

theorem card_active_eq_visStar_T {d m : ℕ} [NeZero d] {hd : 3 ≤ d} {hm : 1 ≤ m}
    {a0 a1 g : Fin d → ℕ} {i : Bool}
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec) :
    (Finset.univ.filter fun c : Fin (d + 1) =>
      x ∈ (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.toColorGraph.active c).card =
    (Finset.univ.filter fun c : Fin (d + 1) =>
      ((partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil).2 c |>.isRight).card := by
  congr 1
  exact Finset.filter_congr fun c _ => by
    simp only [TreeSpec.toColorGraph, TreeSpec.bareStarAt, RWord.neighbor_nil, Set.mem_ofPred_eq]
    by_cases h : (x.1.1 (RWord.single c)).1 = true <;> simp [h]

theorem card_active_eq_visStar_U {d m : ℕ} [NeZero d] {hd : 3 ≤ d} {hm : 1 ≤ m}
    {a0 a1 g : Fin d → ℕ} {i : Bool}
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) :
    (Finset.univ.filter fun c : Fin (d + 1) =>
      x ∈ (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.toColorGraph.active c).card =
    (Finset.univ.filter fun c : Fin (d + 1) =>
      ((partialBlockSpec d hd m hm a0 a1 g i).projStar
        ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)).2 c |>.isRight).card := by
  congr 1
  exact Finset.filter_congr fun c _ => by
    simp only [TreeSpec.toColorGraph, projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, Set.mem_ofPred_eq]
    by_cases h : (x.1.1 (RWord.single c)).1 = true <;> simp [h]

section ConcreteAssemblyProof

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-! #### Helper: every old vertex reaches a terminal in its own partial forest (§7.3) -/

theorem exists_forward_path_T {i : Bool} (x : FullTree (partialBlockSpec d hd m hm aT0 aT1 g i).visTreeSpec) :
    ∃ (w : List (Fin (d + 1))),
      colorWalkValid (partialBlockSpec d hd m hm aT0 aT1 g i).visTreeSpec.toColorGraph w x ∧
      colorWalkEnd (partialBlockSpec d hd m hm aT0 aT1 g i).visTreeSpec.toColorGraph w x ∈
        termSetT hd hm aT0 aT1 g i := by
  let spec := (partialBlockSpec d hd m hm aT0 aT1 g i).visTreeSpec
  suffices ∀ (k : ℕ) (y : FullTree spec), 2 * m - (y.1.1 RWord.nil).2.1.1 = k →
      ∃ w : List (Fin (d + 1)), colorWalkValid spec.toColorGraph w y ∧
        colorWalkEnd spec.toColorGraph w y ∈ termSetT hd hm aT0 aT1 g i by
    exact this (2 * m - (x.1.1 RWord.nil).2.1.1) x rfl
  intro k
  induction k with
  | zero =>
    intro y hy
    have htm : (y.1.1 RWord.nil).2.1.1 = 2 * m := by have := (y.1.1 RWord.nil).2.1.2; omega
    exact ⟨[], trivial, htm⟩
  | succ k ih =>
    intro y hy
    have hnt : (y.1.1 RWord.nil).2.1.1 < 2 * m := by have := (y.1.1 RWord.nil).2.1.2; omega
    have hst := y.2.1.2.2.2.2 RWord.nil y.2.1.1
    have hfwd_pos : 0 < (fwdColors (spec.bareStarAt y.1.1 RWord.nil)).card := by
      by_cases h0 : (y.1.1 RWord.nil).2.1.1 = 0
      · rw [(hst.2.1 h0).1]; omega
      · rw [(hst.2.2.1 (Nat.pos_of_ne_zero h0) hnt).2]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hfwd_pos
    rcases (Finset.mem_filter.mp hc).2 with ⟨lvl', v, hst_c, hlvl'⟩
    have hact : (y.1.1 (RWord.single c)).1 = true := by
      by_contra hno
      simp [TreeSpec.bareStarAt, RWord.neighbor_nil, hno] at hst_c
    have hnext_lvl : ((spec.fullTurn c y).1.1 RWord.nil).2.1.1 = (y.1.1 RWord.nil).2.1.1 + 1 := by
      rw [spec.fullTurn_val_of_active c hact]
      simp only [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.step_nil]
      simp only [TreeSpec.bareStarAt, RWord.neighbor_nil, hact, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hst_c
      rw [hst_c.1]; exact hlvl'
    obtain ⟨w, hval, hend⟩ := ih (spec.fullTurn c y) (by rw [hnext_lvl]; omega)
    exact ⟨c :: w, ⟨hact, hval⟩, hend⟩

theorem exists_forward_path_U {i : Bool} (x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec) :
    ∃ (w : List (Fin (d + 1))),
      colorWalkValid (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec.toColorGraph w x ∧
      colorWalkEnd (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec.toColorGraph w x ∈
        termSetU hd hm aU0 aU1 g i := by
  let bspec := partialBlockSpec d hd m hm aU0 aU1 g i
  let spec := bspec.kTreeSpec
  suffices ∀ (k : ℕ) (y : FullTree spec), 2 * m - (y.1.1 RWord.nil).2.1.1 = k →
      ∃ w : List (Fin (d + 1)), colorWalkValid spec.toColorGraph w y ∧
        colorWalkEnd spec.toColorGraph w y ∈ termSetU hd hm aU0 aU1 g i by
    exact this (2 * m - (x.1.1 RWord.nil).2.1.1) x rfl
  intro k
  induction k with
  | zero =>
    intro y hy
    have htm : (y.1.1 RWord.nil).2.1.1 = 2 * m := by have := (y.1.1 RWord.nil).2.1.2; omega
    exact ⟨[], trivial, htm⟩
  | succ k ih =>
    intro y hy
    have hnt : (y.1.1 RWord.nil).2.1.1 < 2 * m := by have := (y.1.1 RWord.nil).2.1.2; omega
    have hst := (y.2.1.2.2.2.2 RWord.nil y.2.1.1).1
    have hfwd_pos : 0 < (fwdColors (bspec.projStar (spec.bareStarAt y.1.1 RWord.nil))).card := by
      by_cases h0 : (y.1.1 RWord.nil).2.1.1 = 0
      · rw [(hst.2.1 h0).1]; omega
      · rw [(hst.2.2.1 (Nat.pos_of_ne_zero h0) hnt).2]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hfwd_pos
    rcases (Finset.mem_filter.mp hc).2 with ⟨lvl', v, hst_c, hlvl'⟩
    have hact : (y.1.1 (RWord.single c)).1 = true := by
      by_contra hno
      simp [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, hno] at hst_c
    have hnext_lvl : ((spec.fullTurn c y).1.1 RWord.nil).2.1.1 = (y.1.1 RWord.nil).2.1.1 + 1 := by
      rw [spec.fullTurn_val_of_active c hact]
      simp only [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.step_nil]
      simp only [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, hact, ↓reduceIte] at hst_c
      change Sum.inr ((y.1.1 (RWord.single c)).2.1, (y.1.1 (RWord.nil.edgeWord c)).2.2.1.1) = Sum.inr (lvl', v) at hst_c
      injection hst_c with hpair
      rw [(Prod.mk.inj hpair).1]; exact hlvl'
    obtain ⟨w, hval, hend⟩ := ih (spec.fullTurn c y) (by rw [hnext_lvl]; omega)
    exact ⟨c :: w, ⟨hact, hval⟩, hend⟩

/-! #### Modular helper lemmas and bundles for `exists_assembledForest` -/

theorem reindex_homeo_preserves {X Γ ι : Type*} [TopologicalSpace X] [AddCommGroup Γ]
    {N : ℕ} (e : ι ≃ Fin N)
    (D R : ι → {S : Set X // IsClopen S})
    (μD : ∀ i, ClopenCharge (D i).1 Γ) (μR : ∀ i, ClopenCharge (R i).1 Γ)
    (f : ∀ k : Fin N, (D (e.symm k)).1 ≃ₜ (R (e.symm k)).1)
    (hf : ∀ k, (μD (e.symm k)).Preserves (μR (e.symm k)) (f k)) :
    ∃ g : ∀ i : ι, (D i).1 ≃ₜ (R i).1,
      (∀ i, (μD i).Preserves (μR i) (g i)) ∧
      (∀ (i : ι) (x : (D i).1), (g i x).1 = (f (e i) ⟨x.1, (e.symm_apply_apply i).symm ▸ x.2⟩).1) := by
  have hstep : ∀ k : Fin N, ∃ g : (D (e.symm k)).1 ≃ₜ (R (e.symm k)).1,
      (μD (e.symm k)).Preserves (μR (e.symm k)) g ∧
      ∀ x : (D (e.symm k)).1, (g x).1 = (f (e (e.symm k)) ⟨x.1, (e.symm_apply_apply (e.symm k)).symm ▸ x.2⟩).1 := fun k =>
    ⟨f k, hf k, fun x => by
      have hk : e (e.symm k) = k := e.apply_symm_apply k
      have hcast : ∀ (k₁ k₂ : Fin N), k₁ = k₂ →
          ∀ (h1 : x.1 ∈ (D (e.symm k₁)).1) (h2 : x.1 ∈ (D (e.symm k₂)).1),
            (f k₁ ⟨x.1, h1⟩).1 = (f k₂ ⟨x.1, h2⟩).1 := by rintro _ _ rfl _ _; rfl
      exact hcast k (e (e.symm k)) hk.symm x.2 _⟩
  have hall : ∀ i : ι, ∃ g : (D i).1 ≃ₜ (R i).1,
      (μD i).Preserves (μR i) g ∧
      ∀ x : (D i).1, (g x).1 = (f (e i) ⟨x.1, (e.symm_apply_apply i).symm ▸ x.2⟩).1 := fun i => by
    have h := hstep (e i)
    rwa [e.symm_apply_apply i] at h
  exact ⟨fun i => (hall i).choose, fun i => (hall i).choose_spec.1, fun i => (hall i).choose_spec.2⟩

def cStarClass : ColClass d hd := ⟨cStar d, cStar_ne_cThree hd⟩

def newDom {P : Type} [TopologicalSpace P] (idx : NewIdx d hd g) :
    {S : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g P) // IsClopen S} :=
  match idx with
  | .rj0 _ c z => (embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)
  | .rj1 _ c z => (embR0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)
  | .qExtra _ => (embQ0 hd hm aT0 aT1 aU0 aU1 g).rangeClopen
  | .beta => (embQ0 hd hm aT0 aT1 aU0 aU1 g).rangeClopen
  | .gamma => (embJ0 hd hm aT0 aT1 aU0 aU1 g).rangeClopen
  | .alpha c z =>
      ⟨if z = visBoxZero g then
          ((embR0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
          ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
        else
          ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1,
       by
        split_ifs
        · exact ((embR0 ..).imageClopen _).2.union ((embJ0 ..).imageClopen _).2
        · exact ((embJ0 ..).imageClopen _).2⟩

def newRng {P : Type} [TopologicalSpace P] (idx : NewIdx d hd g) :
    {S : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g P) // IsClopen S} :=
  match idx with
  | .rj0 _ c z => (embR1 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)
  | .rj1 _ c z => (embJ1 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)
  | .qExtra _ => (embQ1 hd hm aT0 aT1 aU0 aU1 g).rangeClopen
  | .beta =>
      ⟨((embR1 hd hm aT0 aT1 aU0 aU1 g).rangeClopen).1 ∪ ((embJ1 hd hm aT0 aT1 aU0 aU1 g).rangeClopen).1,
       ((embR1 ..).rangeClopen).2.union ((embJ1 ..).rangeClopen).2⟩
  | .gamma => (embQ1 hd hm aT0 aT1 aU0 aU1 g).rangeClopen
  | .alpha c z => (embJ1 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)

theorem newDom_side {P : Type} [TopologicalSpace P] (idx : NewIdx d hd g) :
    (newDom hd hm aT0 aT1 aU0 aU1 g (P := P) idx).1 ⊆ {x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = false} := by
  cases idx with
  | rj0 _ c z => rintro _ ⟨_, _, rfl⟩; rfl
  | rj1 _ c z => rintro _ ⟨_, _, rfl⟩; rfl
  | qExtra _ => rintro _ ⟨_, rfl⟩; rfl
  | beta => rintro _ ⟨_, rfl⟩; rfl
  | gamma => rintro _ ⟨_, rfl⟩; rfl
  | alpha c z =>
    dsimp only [newDom]; split_ifs
    · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rfl
    · rintro _ ⟨_, _, rfl⟩; rfl

theorem newRng_side {P : Type} [TopologicalSpace P] (idx : NewIdx d hd g) :
    (newRng hd hm aT0 aT1 aU0 aU1 g (P := P) idx).1 ⊆ {x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = true} := by
  cases idx with
  | rj0 _ c z => rintro _ ⟨_, _, rfl⟩; rfl
  | rj1 _ c z => rintro _ ⟨_, _, rfl⟩; rfl
  | qExtra _ => rintro _ ⟨_, rfl⟩; rfl
  | beta => rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl
  | gamma => rintro _ ⟨_, rfl⟩; rfl
  | alpha c z => rintro _ ⟨_, _, rfl⟩; rfl

theorem newDisj {P : Type} [TopologicalSpace P] (idx : NewIdx d hd g) :
    Disjoint (newDom hd hm aT0 aT1 aU0 aU1 g (P := P) idx).1 (newRng hd hm aT0 aT1 aU0 aU1 g (P := P) idx).1 :=
  Set.disjoint_left.mpr fun x h1 h2 => by
    have s0 := newDom_side hd hm aT0 aT1 aU0 aU1 g idx h1
    have s1 := newRng_side hd hm aT0 aT1 aU0 aU1 g idx h2
    simp only [Set.mem_ofPred_eq] at s0 s1; rw [s0] at s1; cases s1


end ConcreteAssemblyProof
end Assembly
end Paper3
