import Paper3.Thm1LoadOps

/-!
# Paper 3, §8.1: Named auxiliary route loads (`term0/1`, `qId`, `beta`, `gamma`, `alpha`, `rj`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Theorem1

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly TableAlgebra

/-! ### 2. Concrete Auxiliary Loads and §8.1 One-Sided Routing on `AssembledForest` -/

section SpectraVerification

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
variable (AF : AssembledForest hd hm aT0 aT1 aU0 aU1 g)

/-- Helper: `AF.G.sideSet` agrees with `assembledSide`. -/
theorem side_eq (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    AF.G.side x = assembledSide hd hm aT0 aT1 aU0 aU1 g x := congrFun AF.hSide x

/-! #### Named single-route `matchingLoad`s on `AF.G` -/

/-- Terminal-0 route `Θ₀ → R₁` with weight `w : Theta0 → ℕ`. -/
def term0Load (w : Theta0 hd hm aT0 aT1 aU0 aU1 g → ℕ) :
    AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  let e0 := embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let h0 := e0.homeoRange
  let h1 := e1.homeoRange
  matchingLoad AF.G (h0.symm.trans h1)
    (fun u => theta0Color hd hm aT0 aT1 aU0 aU1 g (h0.symm u))
    (fun u => w (h0.symm u))

theorem term0Load_dom_sub :
    Set.range (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun ⊆ AF.G.sideSet false := by
  rintro _ ⟨t | t, rfl⟩
  · change AF.G.side _ = false; rw [side_eq]
    change levelSide false (t.1.1.1 RWord.nil).2.1 = false
    have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2; simp [levelSide, ht]
  · change AF.G.side _ = false; rw [side_eq]
    change levelSide false (t.1.1.1 RWord.nil).2.1 = false
    have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2; simp [levelSide, ht]

theorem term0Load_rng_sub :
    Set.range (embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun ⊆ AF.G.sideSet true := by
  rintro _ ⟨_, rfl⟩; change AF.G.side _ = true; rw [side_eq]; rfl

theorem term0Load_valid (w : Theta0 hd hm aT0 aT1 aU0 aU1 g → ℕ) :
    AF.G.ValidLoad (term0Load hd hm AF w) := by
  unfold term0Load
  apply matchingLoad_valid AF.G (term0Load_dom_sub hd hm AF) (term0Load_rng_sub hd hm AF)
  intro u
  let e0 := embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let t := e0.homeoRange.symm u
  have hu : u.1 = e0.toFun t := congrArg Subtype.val (e0.homeoRange.apply_symm_apply u).symm
  rw [hu]
  exact AF.term0_edge t

theorem term0Load_lc {w : Theta0 hd hm aT0 aT1 aU0 aU1 g → ℕ} (hw : IsLocallyConstant w) :
    IsLocallyConstant (term0Load hd hm AF w) := by
  let e0 := embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embR1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  exact matchingLoad_lc AF.G e0.rangeClopen.2 e1.rangeClopen.2
    ((AF.G.sideSet_disjoint false).mono (term0Load_dom_sub hd hm AF) (term0Load_rng_sub hd hm AF))
    (e0.homeoRange.symm.trans e1.homeoRange)
    (((IsLocallyConstant.iff_continuous _).mpr (continuous_theta0Color hd hm aT0 aT1 aU0 aU1 g)).comp_continuous
      e0.homeoRange.symm.continuous)
    (hw.comp_continuous e0.homeoRange.symm.continuous)

/-- Terminal-1 route `R₀ → Θ₁` with weight `w : Theta1 → ℕ`. -/
def term1Load (w : Theta1 hd hm aT0 aT1 aU0 aU1 g → ℕ) :
    AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  let e0 := embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let h0 := e0.homeoRange
  let h1 := e1.homeoRange
  matchingLoad AF.G (h0.symm.trans h1)
    (fun u => theta1Color hd hm aT0 aT1 aU0 aU1 g (h0.symm u))
    (fun u => w (h0.symm u))

theorem term1Load_dom_sub :
    Set.range (embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun ⊆ AF.G.sideSet false := by
  rintro _ ⟨_, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl

theorem term1Load_rng_sub :
    Set.range (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun ⊆ AF.G.sideSet true := by
  rintro _ ⟨t | t, rfl⟩
  · change AF.G.side _ = true; rw [side_eq]
    change levelSide true (t.1.1.1 RWord.nil).2.1 = true
    have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2; simp [levelSide, ht]
  · change AF.G.side _ = true; rw [side_eq]
    change levelSide true (t.1.1.1 RWord.nil).2.1 = true
    have ht : (t.1.1.1 RWord.nil).2.1.1 = 2 * m := t.2; simp [levelSide, ht]

theorem term1Load_valid (w : Theta1 hd hm aT0 aT1 aU0 aU1 g → ℕ) :
    AF.G.ValidLoad (term1Load hd hm AF w) := by
  unfold term1Load
  apply matchingLoad_valid AF.G (term1Load_dom_sub hd hm AF) (term1Load_rng_sub hd hm AF)
  intro u
  let e0 := embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let t := e0.homeoRange.symm u
  have hu : u.1 = e0.toFun t := congrArg Subtype.val (e0.homeoRange.apply_symm_apply u).symm
  rw [hu]
  exact AF.term1_edge t

theorem term1Load_lc {w : Theta1 hd hm aT0 aT1 aU0 aU1 g → ℕ} (hw : IsLocallyConstant w) :
    IsLocallyConstant (term1Load hd hm AF w) := by
  let e0 := embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  exact matchingLoad_lc AF.G e0.rangeClopen.2 e1.rangeClopen.2
    ((AF.G.sideSet_disjoint false).mono (term1Load_dom_sub hd hm AF) (term1Load_rng_sub hd hm AF))
    (e0.homeoRange.symm.trans e1.homeoRange)
    (((IsLocallyConstant.iff_continuous _).mpr (continuous_theta1Color hd hm aT0 aT1 aU0 aU1 g)).comp_continuous
      e0.homeoRange.symm.continuous)
    (hw.comp_continuous e0.homeoRange.symm.continuous)

/-- Central identity route `Q₀ → Q₁` with constant weight `k`. -/
def qIdLoad (k : ℕ) : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  let e0 := embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  matchingLoad AF.G (e0.homeoRange.symm.trans e1.homeoRange)
    (fun _ => ⟨0, by omega⟩) (fun _ => k)

theorem qIdLoad_valid (k : ℕ) : AF.G.ValidLoad (qIdLoad hd hm AF k) := by
  unfold qIdLoad
  apply matchingLoad_valid AF.G
    (by rintro _ ⟨_, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl)
    (by rintro _ ⟨_, rfl⟩; change AF.G.side _ = true; rw [side_eq]; rfl)
  intro u
  let e0 := embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let q := e0.homeoRange.symm u
  have hu : u.1 = e0.toFun q := congrArg Subtype.val (e0.homeoRange.apply_symm_apply u).symm
  rw [hu]
  exact AF.qId_edge q

theorem qIdLoad_lc (k : ℕ) : IsLocallyConstant (qIdLoad hd hm AF k) := by
  let e0 := embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  let e1 := embQ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
  exact matchingLoad_lc AF.G e0.rangeClopen.2 e1.rangeClopen.2
    (Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h)
    (e0.homeoRange.symm.trans e1.homeoRange) (.const _) (.const _)

/-- Beta route `Q₀ → R₁ ∪ J₁` with constant weight `k`. -/
def betaLoad (k : ℕ) : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  matchingLoad AF.G AF.betaHomeo (fun _ => cThree d hd) (fun _ => k)

theorem betaLoad_valid (k : ℕ) : AF.G.ValidLoad (betaLoad hd hm AF k) := by
  apply matchingLoad_valid AF.G
    (by rintro _ ⟨_, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl)
    (by rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> (change AF.G.side _ = true; rw [side_eq]; rfl))
  intro u
  rcases u.2 with ⟨q, hq⟩
  have h1 := AF.beta_edge q
  have hsub : (⟨(embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun q, ⟨q, rfl⟩⟩ :
      ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1) = u := Subtype.ext hq
  rw [← hq]; simpa [hsub] using h1

theorem betaLoad_lc (k : ℕ) : IsLocallyConstant (betaLoad hd hm AF k) :=
  matchingLoad_lc AF.G (embQ0 ..).rangeClopen.2 ((embR1 ..).rangeClopen.2.union (embJ1 ..).rangeClopen.2)
    (Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
    AF.betaHomeo (.const _) (.const _)

/-- Gamma route `J₀ → Q₁` with constant weight `k`. -/
def gammaLoad (k : ℕ) : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  matchingLoad AF.G AF.gammaHomeo (fun _ => cThree d hd) (fun _ => k)

theorem gammaLoad_valid (k : ℕ) : AF.G.ValidLoad (gammaLoad hd hm AF k) := by
  apply matchingLoad_valid AF.G
    (by rintro _ ⟨_, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl)
    (by rintro _ ⟨_, rfl⟩; change AF.G.side _ = true; rw [side_eq]; rfl)
  intro u
  rcases u.2 with ⟨t, ht⟩
  have h1 := AF.gamma_edge t
  have hsub : (⟨(embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t, ⟨t, rfl⟩⟩ :
      ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).rangeClopen).1) = u := Subtype.ext ht
  rw [← ht]; simpa [hsub] using h1

theorem gammaLoad_lc (k : ℕ) : IsLocallyConstant (gammaLoad hd hm AF k) :=
  matchingLoad_lc AF.G (embJ0 ..).rangeClopen.2 (embQ1 ..).rangeClopen.2
    (Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h)
    AF.gammaHomeo (.const _) (.const _)

/-- Alpha route on cell `(c, z)` with constant weight `k`. -/
def alphaCellLoad (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  matchingLoad AF.G (AF.alphaHomeo c z)
    (fun u => if u.1 ∈ ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen
        (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1
      then palettePerm hd c.1 ⟨0, by omega⟩ else c.1)
    (fun _ => k)

theorem alphaCell_dom_clopen (c : ColClass d hd) (z : GBox g) :
    IsClopen (if z = visBoxZero g then
        ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
        ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
      else ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1) := by
  split_ifs
  · exact ((embR0 ..).imageClopen _).2.union ((embJ0 ..).imageClopen _).2
  · exact ((embJ0 ..).imageClopen _).2

theorem alphaCell_dom_sub (c : ColClass d hd) (z : GBox g) :
    (if z = visBoxZero g then
        ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
        ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
      else ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1) ⊆
      AF.G.sideSet false := by
  split_ifs
  · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> (change AF.G.side _ = false; rw [side_eq]; rfl)
  · rintro _ ⟨_, _, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl

theorem alphaCell_rng_sub (c : ColClass d hd) (z : GBox g) :
    ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell1 hd hm aT0 aT1 aU0 aU1 g c z)).1 ⊆
      AF.G.sideSet true := by
  rintro _ ⟨_, _, rfl⟩; change AF.G.side _ = true; rw [side_eq]; rfl

theorem alphaCellLoad_valid (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    AF.G.ValidLoad (alphaCellLoad hd hm AF c z k) := by
  apply matchingLoad_valid AF.G (alphaCell_dom_sub hd hm AF c z) (alphaCell_rng_sub hd hm AF c z)
  intro u
  have hu := u.2
  by_cases hz : z = visBoxZero g
  · subst hz
    simp only [↓reduceIte] at hu
    rcases hu with hR0 | hJ0
    · simp only [hR0, ↓reduceIte]
      exact AF.alphaR0_edge c u.1 hR0
    · have hnotR0 : u.1 ∉ ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen
          (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 := by
        rintro ⟨_, _, h⟩; rcases hJ0 with ⟨_, _, h'⟩; rw [← h'] at h; cases h
      simp only [hnotR0, ↓reduceIte]
      exact AF.alphaJ0_edge c (visBoxZero g) u.1 hJ0
  · simp only [hz, ↓reduceIte] at hu
    have hnotR0 : u.1 ∉ ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen
        (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 := by
      rintro ⟨_, _, h⟩; rcases hu with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    simp only [hnotR0, ↓reduceIte]
    exact AF.alphaJ0_edge c z u.1 hu

theorem alphaCellLoad_lc (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    IsLocallyConstant (alphaCellLoad hd hm AF c z k) := by
  refine matchingLoad_lc AF.G (alphaCell_dom_clopen hd hm AF c z) ((embJ1 ..).imageClopen _).2
    ((AF.G.sideSet_disjoint false).mono (alphaCell_dom_sub hd hm AF c z) (alphaCell_rng_sub hd hm AF c z))
    (AF.alphaHomeo c z) ?_ (.const _)
  have hcl : IsClopen {u : ↥(if z = visBoxZero g then
        ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
        ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1
      else ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1) |
      u.1 ∈ ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1} :=
    ((embR0 ..).imageClopen _).2.preimage continuous_subtypeVal
  exact locallyConstant_if hcl (.const _) (.const _)

/-- First `R, J` route on side 0 (`J₀(c, z) → R₁(c, z)`) with constant weight `k`. -/
def rj0CellLoad (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  matchingLoad AF.G (AF.rj0_first c z) (fun _ => palettePerm hd c.1 ⟨3, by omega⟩) (fun _ => k)

theorem rj0CellLoad_valid (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    AF.G.ValidLoad (rj0CellLoad hd hm AF c z k) :=
  matchingLoad_valid AF.G
    (by rintro _ ⟨_, _, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl)
    (by rintro _ ⟨_, _, rfl⟩; change AF.G.side _ = true; rw [side_eq]; rfl)
    (AF.rj0_first c z) _ (fun u => AF.rj0_first_edge c z u.1 u.2) _

theorem rj0CellLoad_lc (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    IsLocallyConstant (rj0CellLoad hd hm AF c z k) :=
  matchingLoad_lc AF.G ((embJ0 ..).imageClopen _).2 ((embR1 ..).imageClopen _).2
    (Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h)
    (AF.rj0_first c z) (.const _) (.const _)

/-- First `R, J` route on side 1 (`R₀(c, z) → J₁(c, z)`) with constant weight `k`. -/
def rj1CellLoad (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
  matchingLoad AF.G (AF.rj1_first c z) (fun _ => palettePerm hd c.1 ⟨3, by omega⟩) (fun _ => k)

theorem rj1CellLoad_valid (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    AF.G.ValidLoad (rj1CellLoad hd hm AF c z k) :=
  matchingLoad_valid AF.G
    (by rintro _ ⟨_, _, rfl⟩; change AF.G.side _ = false; rw [side_eq]; rfl)
    (by rintro _ ⟨_, _, rfl⟩; change AF.G.side _ = true; rw [side_eq]; rfl)
    (AF.rj1_first c z) _ (fun u => AF.rj1_first_edge c z u.1 u.2) _

theorem rj1CellLoad_lc (c : ColClass d hd) (z : GBox g) (k : ℕ) :
    IsLocallyConstant (rj1CellLoad hd hm AF c z k) :=
  matchingLoad_lc AF.G ((embR0 ..).imageClopen _).2 ((embJ1 ..).imageClopen _).2
    (Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h)
    (AF.rj1_first c z) (.const _) (.const _)

/-! #### Combined one-sided loads (§8.1) -/

/-- Auxiliary load for covering side 0 on `k` copies: `term0 + alpha + qId` (§8.1). -/
def auxLoad0 (k : ℕ) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) (i : Fin (d + 1)) : ℕ :=
  term0Load hd hm AF (fun _ => k) x i +
  (∑ p : ColClass d hd × GBox g, alphaCellLoad hd hm AF p.1 p.2 k x i) +
  qIdLoad hd hm AF k x i

theorem auxLoad0_valid (k : ℕ) : AF.G.ValidLoad (auxLoad0 hd hm AF k) :=
  validLoad_add (validLoad_add (term0Load_valid hd hm AF _)
    (validLoad_sum Finset.univ _ fun p _ => alphaCellLoad_valid hd hm AF p.1 p.2 k))
    (qIdLoad_valid hd hm AF k)

theorem auxLoad0_lc (k : ℕ) : IsLocallyConstant (auxLoad0 hd hm AF k) :=
  locallyConstant_add_load (locallyConstant_add_load (term0Load_lc hd hm AF (.const k))
    (locallyConstant_sum_load Finset.univ _ fun p _ => alphaCellLoad_lc hd hm AF p.1 p.2 k))
    (qIdLoad_lc hd hm AF k)

/-- Auxiliary load for covering side 1 on `k` copies: `term1 + beta + gamma` (§8.1). -/
def auxLoad1 (k : ℕ) (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) (i : Fin (d + 1)) : ℕ :=
  term1Load hd hm AF (fun _ => k) x i + betaLoad hd hm AF k x i + gammaLoad hd hm AF k x i

theorem auxLoad1_valid (k : ℕ) : AF.G.ValidLoad (auxLoad1 hd hm AF k) :=
  validLoad_add (validLoad_add (term1Load_valid hd hm AF _) (betaLoad_valid hd hm AF k))
    (gammaLoad_valid hd hm AF k)

theorem auxLoad1_lc (k : ℕ) : IsLocallyConstant (auxLoad1 hd hm AF k) :=
  locallyConstant_add_load (locallyConstant_add_load (term1Load_lc hd hm AF (.const k))
    (betaLoad_lc hd hm AF k)) (gammaLoad_lc hd hm AF k)

/-- Combine four old-space loads into a single load on `OldSpace ⊆ AssembledV`. -/
def combineOldLoads
    (ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ)
    (ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ)
    (ℓU0 : SpU0 hd hm aU0 aU1 g → Fin (d + 1) → ℕ)
    (ℓU1 : SpU1 hd hm aU0 aU1 g → Fin (d + 1) → ℕ)
    (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) (i : Fin (d + 1)) : ℕ :=
  embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g) ℓT0 x i +
  embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g) ℓT1 x i +
  embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g) ℓU0 x i +
  embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g) ℓU1 x i

theorem combineOldLoads_valid
    {ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓU0 : SpU0 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    {ℓU1 : SpU1 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    (hT0 : (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.ValidLoad ℓT0)
    (hT1 : (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.ValidLoad ℓT1)
    (hU0 : (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.ValidLoad ℓU0)
    (hU1 : (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.ValidLoad ℓU1) :
    AF.G.ValidLoad (combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1) :=
  validLoad_add (validLoad_add (validLoad_add
    (embedOldLoad_valid _ _ AF.G (fun x c h => (AF.oldT0_active x c).mpr (Or.inl h)) AF.oldT0_turn_old hT0)
    (embedOldLoad_valid _ _ AF.G (fun x c h => (AF.oldT1_active x c).mpr (Or.inl h)) AF.oldT1_turn_old hT1))
    (embedOldLoad_valid _ _ AF.G (fun x c h => (AF.oldU0_active x c).mpr (Or.inl h)) AF.oldU0_turn_old hU0))
    (embedOldLoad_valid _ _ AF.G (fun x c h => (AF.oldU1_active x c).mpr (Or.inl h)) AF.oldU1_turn_old hU1)

theorem combineOldLoads_lc
    {ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓU0 : SpU0 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    {ℓU1 : SpU1 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    (hT0 : IsLocallyConstant ℓT0) (hT1 : IsLocallyConstant ℓT1)
    (hU0 : IsLocallyConstant ℓU0) (hU1 : IsLocallyConstant ℓU1) :
    IsLocallyConstant (combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1) :=
  locallyConstant_add_load (locallyConstant_add_load (locallyConstant_add_load
    (embedOldLoad_lc _ hT0) (embedOldLoad_lc _ hT1)) (embedOldLoad_lc _ hU0)) (embedOldLoad_lc _ hU1)


end SpectraVerification
end Theorem1
end Paper3
