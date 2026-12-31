import Mathlib.Data.Fintype.Perm
import Paper3.PartialForests
import Paper3.TreeMarkov

/-!
# Paper 3, §6.1: Ordered lists, level masses, and star aggregation (`ordListToBalancedStars`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-! ### §6.1: Unified ordered-list → `BalancedStars` engine -/

/-- Index `0 : Fin d` (a backward slot at every level `j > 0` since `d ≥ 3`). -/
def rZero {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩

/-- Index `d - 1 : Fin d` (the forward slot at internal levels and discarded slot at terminals). -/
def rLast {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨d - 1, by omega⟩

theorem rZero_ne_rLast {d : ℕ} (hd : 3 ≤ d) : rZero hd ≠ rLast hd := by
  simp [rZero, rLast, Fin.ext_iff]; omega

/-- Ordered `d`-list of colors, visible vectors, a block choice from `Block`, and block-slot
permutation `π : Equiv.Perm (Fin d)` (§6.1). -/
abbrev OrdList (d : ℕ) {p0 p1 pg : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ)
    (Block : Type) :=
  {C : Fin d → Fin (d + 1) // Function.Injective C} ×
  (Fin d → ThreeBox a0 a1 g) ×
  Block ×
  Equiv.Perm (Fin d)

/-- Level masses `N_0 = (d - 1)^(2m)`, `N_j = d * (d - 1)^(2m - j)` for `1 ≤ j ≤ 2m` (§6.1). -/
def levelMass (d m : ℕ) (j : Fin (2 * m + 1)) : ℚ :=
  if j.1 = 0 then ((d - 1 : ℕ) : ℚ) ^ (2 * m)
  else (d : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (2 * m - j.1)

theorem levelMass_ge_one {d m : ℕ} (hd : 3 ≤ d) (j : Fin (2 * m + 1)) :
    (1 : ℚ) ≤ levelMass d m j := by
  unfold levelMass
  have hh : (1 : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 1 ≤ d by omega)
  split_ifs
  · exact one_le_pow₀ hh
  · exact one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ hh)

theorem levelMass_pos {d m : ℕ} (hd : 3 ≤ d) (j : Fin (2 * m + 1)) :
    0 < levelMass d m j :=
  lt_of_lt_of_le zero_lt_one (levelMass_ge_one hd j)

/-- Turn an ordered list `L` at level `lvl` into a `StarData` over any edge-label type `E`
using `mkE : ThreeBox a0 a1 g → Block → Fin d → E` (§6.1). -/
def ordStar {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {Block E : Type}
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (lvl : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) :
    Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × E)) :=
  (lvl, fun c =>
    if h : ∃ r : Fin d, L.1.1 r = c then
      let r := Classical.choose h
      let e := mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r)
      if _h0 : lvl.1 = 0 then
        Sum.inr (⟨1, by omega⟩, e)
      else if _htm : lvl.1 = 2 * m then
        if r = rLast hd then Sum.inl () else Sum.inr (⟨lvl.1 - 1, by omega⟩, e)
      else
        if r = rLast hd then Sum.inr (⟨lvl.1 + 1, by omega⟩, e)
        else Sum.inr (⟨lvl.1 - 1, by omega⟩, e)
    else Sum.inl ())

theorem ordStar_apply {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {Block E : Type}
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (lvl : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) (r : Fin d) :
    (ordStar hd hm mkE lvl L).2 (L.1.1 r) =
      if _h0 : lvl.1 = 0 then Sum.inr (⟨1, by omega⟩, mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r))
      else if _htm : lvl.1 = 2 * m then
        if r = rLast hd then Sum.inl () else Sum.inr (⟨lvl.1 - 1, by omega⟩, mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r))
      else
        if r = rLast hd then Sum.inr (⟨lvl.1 + 1, by omega⟩, mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r))
        else Sum.inr (⟨lvl.1 - 1, by omega⟩, mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r)) := by
  have hex : ∃ j : Fin d, L.1.1 j = L.1.1 r := ⟨r, rfl⟩
  have hch : Classical.choose hex = r := L.1.2 (Classical.choose_spec hex)
  simp only [ordStar, dite_eq_left hex, hch]

theorem ordStar_apply_not_mem {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ}
    {Block E : Type} (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (lvl : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) {c : Fin (d + 1)}
    (hc : ∀ r : Fin d, L.1.1 r ≠ c) :
    (ordStar hd hm mkE lvl L).2 c = Sum.inl () := by
  have hno : ¬ ∃ r : Fin d, L.1.1 r = c := fun ⟨r, hr⟩ => hc r hr
  simp only [ordStar, dite_eq_right hno]

/-- Forward slots at level `j` (`Finset.univ` at `j = 0`, `{rLast hd}` at `0 < j < 2m`, `∅` at `2m`). -/
def fwdSlots {d m : ℕ} (hd : 3 ≤ d) (j : Fin (2 * m + 1)) : Finset (Fin d) :=
  if j.1 = 0 then Finset.univ else if j.1 = 2 * m then ∅ else {rLast hd}

/-- Backward slots at level `j` (`∅` at `j = 0`, `Finset.univ.erase (rLast hd)` at `j > 0`). -/
def bwdSlots {d m : ℕ} (hd : 3 ≤ d) (j : Fin (2 * m + 1)) : Finset (Fin d) :=
  if j.1 = 0 then ∅ else Finset.univ.erase (rLast hd)

/-- Forward slot mass of an ordered-list weight function `w` on `(j, c, e)`. -/
def fwdSlotMass {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {Block E : Type} [Fintype Block]
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (w : Fin (2 * m + 1) → OrdList d a0 a1 g Block → ℚ)
    (j : Fin (2 * m + 1)) (c : Fin (d + 1)) (e : E) : ℚ :=
  ∑ L : OrdList d a0 a1 g Block,
    ∑ r ∈ fwdSlots hd j,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then w j L else 0

/-- Backward slot mass of an ordered-list weight function `w` on `(j, c, e)`. -/
def bwdSlotMass {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {Block E : Type} [Fintype Block]
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (w : Fin (2 * m + 1) → OrdList d a0 a1 g Block → ℚ)
    (j : Fin (2 * m + 1)) (c : Fin (d + 1)) (e : E) : ℚ :=
  ∑ L : OrdList d a0 a1 g Block,
    ∑ r ∈ bwdSlots hd j,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then w j L else 0

theorem ordStar_eq_inr_iff_fwd {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ}
    {Block E : Type} (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (j₁ j₂ : Fin (2 * m + 1)) (hj : j₂.1 = j₁.1 + 1) (L : OrdList d a0 a1 g Block)
    (c : Fin (d + 1)) (e : E) :
    (ordStar hd hm mkE j₁ L).2 c = Sum.inr (j₂, e) ↔
      ∃ r ∈ fwdSlots hd j₁, L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e := by
  have hj1_lt : j₁.1 < 2 * m := by have := j₂.2; omega
  have hj1_ne : j₁.1 ≠ 2 * m := by omega
  constructor
  · intro h
    by_cases hex : ∃ r : Fin d, L.1.1 r = c
    · rcases hex with ⟨r, rfl⟩
      rw [ordStar_apply hd hm mkE j₁ L r] at h
      by_cases h0 : j₁.1 = 0
      · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h
        exact ⟨r, by simp [fwdSlots, h0], rfl, h.2⟩
      · simp only [h0, hj1_ne, ↓reduceDIte] at h
        by_cases hrl : r = rLast hd
        · subst hrl
          simp only [↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          exact ⟨rLast hd, by simp [fwdSlots, h0, hj1_ne], rfl, h.2⟩
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          have := congrArg Fin.val h.1; dsimp only at this; omega
    · push Not at hex
      rw [ordStar_apply_not_mem hd hm mkE j₁ L hex] at h; cases h
  · rintro ⟨r, hr, rfl, he⟩
    rw [ordStar_apply hd hm mkE j₁ L r]
    by_cases h0 : j₁.1 = 0
    · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), he⟩
    · simp only [fwdSlots, h0, hj1_ne, ↓reduceIte, Finset.mem_singleton] at hr
      subst hr
      simp only [h0, hj1_ne, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), he⟩

theorem ordStar_eq_inr_iff_bwd {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ}
    {Block E : Type} (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (j₁ j₂ : Fin (2 * m + 1)) (hj : j₁.1 = j₂.1 + 1) (L : OrdList d a0 a1 g Block)
    (c : Fin (d + 1)) (e : E) :
    (ordStar hd hm mkE j₁ L).2 c = Sum.inr (j₂, e) ↔
      ∃ r ∈ bwdSlots hd j₁, L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e := by
  have hj1_ne0 : j₁.1 ≠ 0 := by omega
  constructor
  · intro h
    by_cases hex : ∃ r : Fin d, L.1.1 r = c
    · rcases hex with ⟨r, rfl⟩
      rw [ordStar_apply hd hm mkE j₁ L r] at h
      simp only [hj1_ne0, ↓reduceDIte] at h
      by_cases htm : j₁.1 = 2 * m
      · simp only [htm, ↓reduceDIte] at h
        by_cases hrl : r = rLast hd
        · simp only [hrl, ↓reduceIte] at h; cases h
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          exact ⟨r, by simp [bwdSlots, hj1_ne0, hrl], rfl, h.2⟩
      · simp only [htm, ↓reduceDIte] at h
        by_cases hrl : r = rLast hd
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          have := congrArg Fin.val h.1; dsimp only at this; omega
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          exact ⟨r, by simp [bwdSlots, hj1_ne0, hrl], rfl, h.2⟩
    · push Not at hex
      rw [ordStar_apply_not_mem hd hm mkE j₁ L hex] at h; cases h
  · rintro ⟨r, hr, rfl, he⟩
    simp only [bwdSlots, hj1_ne0, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    rw [ordStar_apply hd hm mkE j₁ L r]
    simp only [hj1_ne0, ↓reduceDIte]
    by_cases htm : j₁.1 = 2 * m
    · simp only [htm, hr, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), he⟩
    · simp only [htm, hr, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), he⟩

theorem ordStar_eq_inr_adj {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ}
    {Block E : Type} (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (j₁ j₂ : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) (c : Fin (d + 1)) (e : E)
    (h : (ordStar hd hm mkE j₁ L).2 c = Sum.inr (j₂, e)) :
    j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1 := by
  by_cases hex : ∃ r : Fin d, L.1.1 r = c
  · rcases hex with ⟨r, rfl⟩
    rw [ordStar_apply hd hm mkE j₁ L r] at h
    by_cases h0 : j₁.1 = 0
    · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h
      left; have := congrArg Fin.val h.1; dsimp only at this; omega
    · simp only [h0, ↓reduceDIte] at h
      by_cases htm : j₁.1 = 2 * m
      · simp only [htm, ↓reduceDIte] at h
        by_cases hrl : r = rLast hd
        · simp only [hrl, ↓reduceIte] at h; cases h
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          right; have := congrArg Fin.val h.1; dsimp only at this; omega
      · simp only [htm, ↓reduceDIte] at h
        by_cases hrl : r = rLast hd
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          left; have := congrArg Fin.val h.1; dsimp only at this; omega
        · simp only [hrl, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
          right; have := congrArg Fin.val h.1; dsimp only at this; omega
  · push Not at hex
    rw [ordStar_apply_not_mem hd hm mkE j₁ L hex] at h; cases h

/-- Push a slot-balanced ordered-list weight function `w` forward to a `BalancedStars spec`!
Works simultaneously for `specB.visTreeSpec` and `specB.kTreeSpec` (both have `Col = Fin (d + 1)`
and `VType = Fin (2 * m + 1)` definitionally!). -/
def ordListToBalancedStars {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block E : Type} [Fintype Block]
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [TotallyDisconnectedSpace E] [Inhabited E]
    (side : Fin (2 * m + 1) → Bool)
    (allowedStar : Set (Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × E))))
    (isCl : IsClosed allowedStar) (neS : allowedStar.Nonempty)
    (bip : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) → side t' = !side s.1)
    (deg : ∀ s ∈ allowedStar, 2 ≤ (Finset.univ.filter fun c => (s.2 c).isRight).card ∧
      (Finset.univ.filter fun c => (s.2 c).isRight).card ≤ d)
    (ext : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) →
      ∃ s' ∈ allowedStar, s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, e))
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (w : Fin (2 * m + 1) → OrdList d a0 a1 g Block → ℚ)
    (hnonneg : ∀ j L, 0 ≤ w j L)
    (hpos_ex : ∃ j L, 0 < w j L)
    (hallow : ∀ j L, 0 < w j L → ordStar hd hm mkE j L ∈ allowedStar)
    (hbal : ∀ (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : E),
      fwdSlotMass hd mkE w j c e = bwdSlotMass hd mkE w ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e) :
    BalancedStars (d := d)
      { Col := Fin (d + 1), VType := Fin (2 * m + 1), side := side, E := E,
        allowedStar := allowedStar, isClosed_allowedStar := isCl, nonempty_allowedStar := neS,
        star_bipartite := bip, star_deg := deg, star_extend := ext } := by
  let sp : TreeSpec d :=
    { Col := Fin (d + 1), VType := Fin (2 * m + 1), side := side, E := E,
      allowedStar := allowedStar, isClosed_allowedStar := isCl, nonempty_allowedStar := neS,
      star_bipartite := bip, star_deg := deg, star_extend := ext }
  let suppPairs : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block) :=
    Finset.univ.filter fun p => 0 < w p.1 p.2
  let stars : Finset sp.StarData := suppPairs.image fun p => ordStar hd hm mkE p.1 p.2
  let wStar : sp.StarData → ℚ := fun s =>
    ∑ L : OrdList d a0 a1 g Block, if ordStar hd hm mkE s.1 L = s then w s.1 L else 0
  have hstars_ne : stars.Nonempty := by
    rcases hpos_ex with ⟨j, L, hpos⟩
    exact ⟨ordStar hd hm mkE j L, Finset.mem_image.mpr ⟨(j, L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩⟩
  have hstars_allow : ∀ s ∈ stars, s ∈ sp.allowedStar := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨j, L⟩, hp, rfl⟩
    exact hallow j L (Finset.mem_filter.mp hp).2
  have hwStar_pos : ∀ s ∈ stars, 0 < wStar s := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨j, L⟩, hp, rfl⟩
    have hpos : 0 < w j L := (Finset.mem_filter.mp hp).2
    refine Finset.sum_pos' (fun L' _ => by split_ifs; exact hnonneg _ _; exact le_rfl) ?_
    exact ⟨L, Finset.mem_univ L, by simp [ordStar, hpos]⟩
  have hslot_eq : ∀ (t₁ t₂ : Fin (2 * m + 1)) (c : Fin (d + 1)) (e : E),
      slotMass sp stars wStar t₁ c t₂ e =
      ∑ L : OrdList d a0 a1 g Block,
        if (ordStar hd hm mkE t₁ L).2 c = Sum.inr (t₂, e) then w t₁ L else 0 := by
    intro t₁ t₂ c e
    unfold slotMass
    simp only [wStar]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (Eq.refl _) fun L _ => ?_
    by_cases hw0 : w t₁ L = 0
    · have hz : (if (ordStar hd hm mkE t₁ L).2 c = Sum.inr (t₂, e) then w t₁ L else 0) = 0 := by simp [hw0]
      rw [hz]
      exact Finset.sum_eq_zero fun s hs => by rw [(Finset.mem_filter.mp hs).2.1, hw0]; simp
    · have hwpos : 0 < w t₁ L := lt_of_le_of_ne (hnonneg t₁ L) (Ne.symm hw0)
      have hmem : ordStar hd hm mkE t₁ L ∈ stars :=
        Finset.mem_image.mpr ⟨(t₁, L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩, rfl⟩
      by_cases hc : (ordStar hd hm mkE t₁ L).2 c = Sum.inr (t₂, e)
      · simp only [hc, ↓reduceIte]
        rw [Finset.sum_eq_single (ordStar hd hm mkE t₁ L)]
        · simp [ordStar]
        · intro s hs hne
          have hs1 : s.1 = t₁ := (Finset.mem_filter.mp hs).2.1
          rw [hs1]; exact ite_eq_right (fun h => hne h.symm)
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨hmem, rfl, hc⟩)).elim
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs1 : s.1 = t₁ := (Finset.mem_filter.mp hs).2.1
        have hsc : s.2 c = Sum.inr (t₂, e) := (Finset.mem_filter.mp hs).2.2
        rw [hs1]
        exact ite_eq_right (fun h => hc (by rw [h, hsc]))
  have hslot_fwd : ∀ (t₁ t₂ : Fin (2 * m + 1)) (h : t₂.1 = t₁.1 + 1) (c : Fin (d + 1)) (e : E),
      slotMass sp stars wStar t₁ c t₂ e = fwdSlotMass hd mkE w t₁ c e := by
    intro t₁ t₂ h c e
    rw [hslot_eq t₁ t₂ c e]
    unfold fwdSlotMass
    refine Finset.sum_congr (Eq.refl _) fun L _ => ?_
    by_cases hex : ∃ r ∈ fwdSlots hd t₁, L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e
    · rcases hex with ⟨r₀, hr₀, hc₀, he₀⟩
      have hcond : (ordStar hd hm mkE t₁ L).2 c = Sum.inr (t₂, e) :=
        (ordStar_eq_inr_iff_fwd hd hm mkE t₁ t₂ h L c e).mpr ⟨r₀, hr₀, hc₀, he₀⟩
      rw [ite_eq_left hcond, Finset.sum_eq_single r₀]
      · simp [hc₀, he₀]
      · intro r _ hne
        have : L.1.1 r ≠ c := fun h1 => hne (L.1.2 (h1.trans hc₀.symm))
        simp [this]
      · intro hnot; exact (hnot hr₀).elim
    · have hnot : (ordStar hd hm mkE t₁ L).2 c ≠ Sum.inr (t₂, e) :=
        fun h1 => hex ((ordStar_eq_inr_iff_fwd hd hm mkE t₁ t₂ h L c e).mp h1)
      rw [ite_eq_right hnot]
      exact (Finset.sum_eq_zero fun r hr => ite_eq_right (fun h1 => hex ⟨r, hr, h1⟩)).symm
  have hslot_bwd : ∀ (t₁ t₂ : Fin (2 * m + 1)) (h : t₁.1 = t₂.1 + 1) (c : Fin (d + 1)) (e : E),
      slotMass sp stars wStar t₁ c t₂ e = bwdSlotMass hd mkE w t₁ c e := by
    intro t₁ t₂ h c e
    rw [hslot_eq t₁ t₂ c e]
    unfold bwdSlotMass
    refine Finset.sum_congr (Eq.refl _) fun L _ => ?_
    by_cases hex : ∃ r ∈ bwdSlots hd t₁, L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e
    · rcases hex with ⟨r₀, hr₀, hc₀, he₀⟩
      have hcond : (ordStar hd hm mkE t₁ L).2 c = Sum.inr (t₂, e) :=
        (ordStar_eq_inr_iff_bwd hd hm mkE t₁ t₂ h L c e).mpr ⟨r₀, hr₀, hc₀, he₀⟩
      rw [ite_eq_left hcond, Finset.sum_eq_single r₀]
      · simp [hc₀, he₀]
      · intro r _ hne
        have : L.1.1 r ≠ c := fun h1 => hne (L.1.2 (h1.trans hc₀.symm))
        simp [this]
      · intro hnot; exact (hnot hr₀).elim
    · have hnot : (ordStar hd hm mkE t₁ L).2 c ≠ Sum.inr (t₂, e) :=
        fun h1 => hex ((ordStar_eq_inr_iff_bwd hd hm mkE t₁ t₂ h L c e).mp h1)
      rw [ite_eq_right hnot]
      exact (Finset.sum_eq_zero fun r hr => ite_eq_right (fun h1 => hex ⟨r, hr, h1⟩)).symm
  refine ⟨stars, hstars_ne, hstars_allow, wStar, hwStar_pos, fun t₁ t₂ c e => ?_⟩
  by_cases h12 : t₂.1 = t₁.1 + 1
  · have ht1 : t₁.1 < 2 * m := by have := t₂.2; omega
    have ht2eq : t₂ = ⟨t₁.1 + 1, Nat.succ_lt_succ ht1⟩ := Fin.ext h12
    rw [hslot_fwd t₁ t₂ h12 c e, hslot_bwd t₂ t₁ h12 c e, ht2eq]
    exact hbal t₁ ht1 c e
  · by_cases h21 : t₁.1 = t₂.1 + 1
    · have ht2 : t₂.1 < 2 * m := by have := t₁.2; omega
      have ht1eq : t₁ = ⟨t₂.1 + 1, Nat.succ_lt_succ ht2⟩ := Fin.ext h21
      rw [hslot_bwd t₁ t₂ h21 c e, hslot_fwd t₂ t₁ h21 c e, ht1eq]
      exact (hbal t₂ ht2 c e).symm
    · have hzero1 : slotMass sp stars wStar t₁ c t₂ e = 0 := by
        rw [hslot_eq]
        exact Finset.sum_eq_zero fun L _ => ite_eq_right fun h => by
          rcases ordStar_eq_inr_adj hd hm mkE t₁ t₂ L c e h with h' | h'
          · exact h12 h'
          · exact h21 h'
      have hzero2 : slotMass sp stars wStar t₂ c t₁ e = 0 := by
        rw [hslot_eq]
        exact Finset.sum_eq_zero fun L _ => ite_eq_right fun h => by
          rcases ordStar_eq_inr_adj hd hm mkE t₂ t₁ L c e h with h' | h'
          · exact h21 h'
          · exact h12 h'
      rw [hzero1, hzero2]

/-- Membership of `ordStar j L` in `(ordListToBalancedStars ...).stars` whenever `0 < w j L`. -/
theorem mem_ordListToBalancedStars_stars {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block E : Type} [Fintype Block]
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [TotallyDisconnectedSpace E] [Inhabited E]
    (side : Fin (2 * m + 1) → Bool)
    (allowedStar : Set (Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × E))))
    (isCl : IsClosed allowedStar) (neS : allowedStar.Nonempty)
    (bip : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) → side t' = !side s.1)
    (deg : ∀ s ∈ allowedStar, 2 ≤ (Finset.univ.filter fun c => (s.2 c).isRight).card ∧
      (Finset.univ.filter fun c => (s.2 c).isRight).card ≤ d)
    (ext : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) →
      ∃ s' ∈ allowedStar, s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, e))
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (w : Fin (2 * m + 1) → OrdList d a0 a1 g Block → ℚ)
    (hnonneg : ∀ j L, 0 ≤ w j L)
    (hpos_ex : ∃ j L, 0 < w j L)
    (hallow : ∀ j L, 0 < w j L → ordStar hd hm mkE j L ∈ allowedStar)
    (hbal : ∀ (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : E),
      fwdSlotMass hd mkE w j c e = bwdSlotMass hd mkE w ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e)
    (j : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) (hpos : 0 < w j L) :
    ordStar hd hm mkE j L ∈
      (ordListToBalancedStars hd hm side allowedStar isCl neS bip deg ext mkE w hnonneg hpos_ex hallow hbal).stars :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, L), hpos⟩)

/-- Root-star evaluation of `ordListToBalancedStars`: directly sums `w j L` over all `(j, L)`
whose `ordStar` satisfies `Q`! -/
theorem ordListToBalancedStars_rootStar {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block E : Type} [Fintype Block]
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [TotallyDisconnectedSpace E] [Inhabited E]
    (side : Fin (2 * m + 1) → Bool)
    (allowedStar : Set (Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × E))))
    (isCl : IsClosed allowedStar) (neS : allowedStar.Nonempty)
    (bip : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) → side t' = !side s.1)
    (deg : ∀ s ∈ allowedStar, 2 ≤ (Finset.univ.filter fun c => (s.2 c).isRight).card ∧
      (Finset.univ.filter fun c => (s.2 c).isRight).card ≤ d)
    (ext : ∀ s ∈ allowedStar, ∀ c t' e, s.2 c = Sum.inr (t', e) →
      ∃ s' ∈ allowedStar, s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, e))
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (w : Fin (2 * m + 1) → OrdList d a0 a1 g Block → ℚ)
    (hnonneg : ∀ j L, 0 ≤ w j L)
    (hpos_ex : ∃ j L, 0 < w j L)
    (hallow : ∀ j L, 0 < w j L → ordStar hd hm mkE j L ∈ allowedStar)
    (hbal : ∀ (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : E),
      fwdSlotMass hd mkE w j c e = bwdSlotMass hd mkE w ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e)
    (Q : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × E)) → Prop)
    (hQ : IsClopen {x : FullTree (d := d)
        { Col := Fin (d + 1), VType := Fin (2 * m + 1), side := side, E := E,
          allowedStar := allowedStar, isClosed_allowedStar := isCl, nonempty_allowedStar := neS,
          star_bipartite := bip, star_deg := deg, star_extend := ext } |
      Q (TreeSpec.bareStarAt _ x.1.1 RWord.nil)}) :
    (ordListToBalancedStars hd hm side allowedStar isCl neS bip deg ext mkE w hnonneg hpos_ex hallow hbal).mkTreeMarkovCharge.val ⟨_, hQ⟩ =
    ∑ j : Fin (2 * m + 1), ∑ L : OrdList d a0 a1 g Block,
      if Q (ordStar hd hm mkE j L) then w j L else 0 := by
  let B := ordListToBalancedStars hd hm side allowedStar isCl neS bip deg ext mkE w hnonneg hpos_ex hallow hbal
  rw [B.mkTreeMarkovCharge_rootStar Q hQ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (∑ s ∈ (B.stars.filter Q).filter (fun s => s.1 = j), B.wStar s) =
      ∑ s ∈ (B.stars.filter Q).filter (fun s => s.1 = j),
        ∑ L : OrdList d a0 a1 g Block, if ordStar hd hm mkE j L = s then w j L else 0 :=
    Finset.sum_congr rfl fun s hs => by
      have hs1 : s.1 = j := (Finset.mem_filter.mp hs).2
      change (∑ L : OrdList d a0 a1 g Block, if ordStar hd hm mkE s.1 L = s then w s.1 L else 0) = _
      rw [hs1]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr (Eq.refl _) fun L _ => ?_
  by_cases hw0 : w j L = 0
  · simp [hw0]
  · have hwpos : 0 < w j L := lt_of_le_of_ne (hnonneg j L) (Ne.symm hw0)
    have hmem : ordStar hd hm mkE j L ∈ B.stars :=
      Finset.mem_image.mpr ⟨(j, L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwpos⟩, rfl⟩
    by_cases hQL : Q (ordStar hd hm mkE j L)
    · rw [ite_eq_left hQL, Finset.sum_eq_single (ordStar hd hm mkE j L)]
      · simp
      · intro s _ hne; exact ite_eq_right (fun h => hne h.symm)
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, hQL⟩, rfl⟩)).elim
    · rw [ite_eq_right hQL]
      exact Finset.sum_eq_zero fun s hs => ite_eq_right fun h =>
        hQL (by rw [h]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)


end Charges
end Paper3
