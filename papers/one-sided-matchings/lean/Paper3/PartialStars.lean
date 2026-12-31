import Paper3.VisBox

/-!
# Paper 3, §4.2: Level structure, forward/backward slots, and allowed visible stars `partialVisStar`
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace PartialForests
open TreeSpec BlockTreeSpec TableAlgebra

/-! ### Levels and the partial-forest `BlockTreeSpec d` (§4.1–§4.2) -/

/-- Side of level `lvl : Fin (2 * m + 1)` when `P`-levels sit on side `i` and `A`-levels on `!i`. -/
def levelSide {m : ℕ} (i : Bool) (lvl : Fin (2 * m + 1)) : Bool :=
  if lvl.1 % 2 = 0 then i else !i

theorem levelSide_succ {m : ℕ} (i : Bool) (lvl lvl' : Fin (2 * m + 1))
    (h : lvl'.1 = lvl.1 + 1) : levelSide i lvl' = !levelSide i lvl := by
  simp only [levelSide, h]
  have hmod : (lvl.1 + 1) % 2 = 0 ↔ lvl.1 % 2 ≠ 0 := by omega
  by_cases he : lvl.1 % 2 = 0
  · have hne : (lvl.1 + 1) % 2 ≠ 0 := by omega
    simp [he, hne]
  · have he' : (lvl.1 + 1) % 2 = 0 := by omega
    simp [he, he']

theorem levelSide_adj {m : ℕ} (i : Bool) (lvl lvl' : Fin (2 * m + 1))
    (h : lvl'.1 = lvl.1 + 1 ∨ lvl.1 = lvl'.1 + 1) : levelSide i lvl' = !levelSide i lvl := by
  rcases h with h | h
  · exact levelSide_succ i lvl lvl' h
  · rw [levelSide_succ i lvl' lvl h, Bool.not_not]

/-- Coordinate sum of visible vectors incident to a star `st`. -/
def starVisSum {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g)))
    (b : ThreeIdx p0 p1 pg) : ℕ :=
  ∑ c : Fin (d + 1), match st.2 c with
    | Sum.inl () => 0
    | Sum.inr (_, v) => visBoxVal v b

/-- Forward active colors of a star `st` (leading to level `st.1 + 1`). -/
def fwdColors {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun c => ∃ lvl' v, st.2 c = Sum.inr (lvl', v) ∧ lvl'.1 = st.1.1 + 1

/-- Backward active colors of a star `st` (leading to level `st.1 - 1`). -/
def bwdColors {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun c => ∃ lvl' v, st.2 c = Sum.inr (lvl', v) ∧ st.1.1 = lvl'.1 + 1

/-- Allowed visible stars for the partial forest with levels `P₀, A₀, ..., A_{m-1}, P_m`
where `P`-levels sit on side `i` and `A`-levels on side `!i` (§4.1–§4.2). -/
def partialVisStar (d m : ℕ) {p0 p1 pg : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ)
    (i : Bool) :
    Set (Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))) :=
  {st |
    (∀ c lvl' v, st.2 c = Sum.inr (lvl', v) → lvl'.1 = st.1.1 + 1 ∨ st.1.1 = lvl'.1 + 1) ∧
    (st.1.1 = 0 → (fwdColors st).card = d ∧ (bwdColors st).card = 0) ∧
    (0 < st.1.1 → st.1.1 < 2 * m → (bwdColors st).card = d - 1 ∧ (fwdColors st).card = 1) ∧
    (st.1.1 = 2 * m → (bwdColors st).card = d - 1 ∧ (fwdColors st).card = 0) ∧
    (st.1.1 < 2 * m →
      (∀ r : Fin pg, starVisSum st (Sum.inr (Sum.inr r)) = g r) ∧
      match levelSide i st.1 with
      | false =>
        (∀ r : Fin p0, starVisSum st (Sum.inl r) = a0 r) ∧
        (∀ r : Fin p1, starVisSum st (Sum.inr (Sum.inl r)) ≤ a1 r)
      | true =>
        (∀ r : Fin p0, starVisSum st (Sum.inl r) ≤ a0 r) ∧
        (∀ r : Fin p1, starVisSum st (Sum.inr (Sum.inl r)) = a1 r)) ∧
    (st.1.1 = 2 * m → ∀ b : ThreeIdx p0 p1 pg, starVisSum st b ≤ ThreeTotal a0 a1 g b)}

theorem active_eq_fwd_union_bwd {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {i : Bool}
    {st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))}
    (hst : st ∈ partialVisStar d m a0 a1 g i) :
    (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight) = fwdColors st ∪ bwdColors st ∧
    Disjoint (fwdColors st) (bwdColors st) := by
  constructor
  · ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, fwdColors, bwdColors]
    cases h : st.2 c with
    | inl _ => simp
    | inr p =>
      rcases p with ⟨lvl', v⟩
      simp only [Sum.isRight_inr, true_iff]
      rcases hst.1 c lvl' v h with h1 | h1
      · exact Or.inl ⟨lvl', v, rfl, h1⟩
      · exact Or.inr ⟨lvl', v, rfl, h1⟩
  · rw [Finset.disjoint_left]
    intro c hf hb
    simp only [fwdColors, bwdColors, Finset.mem_filter, Finset.mem_univ, true_and] at hf hb
    rcases hf with ⟨l1, v1, h1, heq1⟩
    rcases hb with ⟨l2, v2, h2, heq2⟩
    rw [h1] at h2
    rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, _⟩
    omega

theorem partialVisStar_card_nonterm {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {i : Bool}
    (hd : 3 ≤ d) {st} (hst : st ∈ partialVisStar d m a0 a1 g i) (hnt : st.1.1 < 2 * m) :
    (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight).card = d := by
  obtain ⟨hu, hdisj⟩ := active_eq_fwd_union_bwd hst
  rw [hu, Finset.card_union_of_disjoint hdisj]
  by_cases h0 : st.1.1 = 0
  · obtain ⟨hf, hb⟩ := hst.2.1 h0; omega
  · obtain ⟨hb, hf⟩ := hst.2.2.1 (Nat.pos_of_ne_zero h0) hnt; omega

theorem partialVisStar_card_term {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {i : Bool}
    {st} (hst : st ∈ partialVisStar d m a0 a1 g i) (ht : st.1.1 = 2 * m) :
    (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight).card = d - 1 := by
  obtain ⟨hu, hdisj⟩ := active_eq_fwd_union_bwd hst
  rw [hu, Finset.card_union_of_disjoint hdisj]
  obtain ⟨hb, hf⟩ := hst.2.2.2.1 ht; omega

/-- Helper: build an allowed visible star at level `lvl` from an injective color list `C`,
visible vectors `V`, and a designated forward index `a : Fin d` (ignored at `lvl = 0` where all
`d` go forward, and deleted at `lvl = 2 * m` where the other `d - 1` go backward). -/
def mkLevelVisStar {d m p0 p1 pg : ℕ} (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ}
    (lvl : Fin (2 * m + 1)) (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeBox a0 a1 g)
    (a : Fin d) :
    Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g)) :=
  (lvl, fun c =>
    if h : ∃ r : Fin d, C r = c then
      let r := Classical.choose h
      if h0 : lvl.1 = 0 then
        Sum.inr (⟨1, by omega⟩, V r)
      else if htm : lvl.1 = 2 * m then
        if r = a then Sum.inl () else Sum.inr (⟨lvl.1 - 1, by omega⟩, V r)
      else
        if r = a then Sum.inr (⟨lvl.1 + 1, by omega⟩, V r)
        else Sum.inr (⟨lvl.1 - 1, by omega⟩, V r)
    else Sum.inl ())

theorem mkLevelVisStar_apply {d m p0 p1 pg : ℕ} (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ}
    (lvl : Fin (2 * m + 1)) {C : Fin d → Fin (d + 1)} (hC : Function.Injective C)
    (V : Fin d → ThreeBox a0 a1 g) (a r : Fin d) :
    (mkLevelVisStar hm lvl C V a).2 (C r) =
      if _h0 : lvl.1 = 0 then Sum.inr (⟨1, by omega⟩, V r)
      else if htm : lvl.1 = 2 * m then
        if r = a then Sum.inl () else Sum.inr (⟨lvl.1 - 1, by omega⟩, V r)
      else
        if r = a then Sum.inr (⟨lvl.1 + 1, by omega⟩, V r)
        else Sum.inr (⟨lvl.1 - 1, by omega⟩, V r) := by
  have hex : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
  have hch : Classical.choose hex = r := hC (Classical.choose_spec hex)
  simp only [mkLevelVisStar, dite_eq_left hex, hch]

theorem mkLevelVisStar_apply_not_mem {d m p0 p1 pg : ℕ} (hm : 1 ≤ m) {a0 : Fin p0 → ℕ}
    {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (lvl : Fin (2 * m + 1)) (C : Fin d → Fin (d + 1))
    (V : Fin d → ThreeBox a0 a1 g) (a : Fin d) {c : Fin (d + 1)} (hc : ∀ r, C r ≠ c) :
    (mkLevelVisStar hm lvl C V a).2 c = Sum.inl () := by
  have hno : ¬ ∃ r : Fin d, C r = c := fun ⟨r, hr⟩ => hc r hr
  simp only [mkLevelVisStar, dite_eq_right hno]

theorem starVisSum_mkLevelVisStar_nonterm {d m p0 p1 pg : ℕ} (hm : 1 ≤ m) {a0 : Fin p0 → ℕ}
    {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {lvl : Fin (2 * m + 1)} (hnt : lvl.1 < 2 * m)
    {C : Fin d → Fin (d + 1)} (hC : Function.Injective C)
    (V : Fin d → ThreeBox a0 a1 g) (a : Fin d) (b : ThreeIdx p0 p1 pg) :
    starVisSum (mkLevelVisStar hm lvl C V a) b = ∑ r : Fin d, visBoxVal (V r) b := by
  unfold starVisSum
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C))]
  · rw [Finset.sum_image (fun x _ y _ h => hC h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mkLevelVisStar_apply hm lvl hC V a r]
    have hne : lvl.1 ≠ 2 * m := by omega
    by_cases h0 : lvl.1 = 0
    · simp only [h0, ↓reduceDIte]
    · by_cases hra : r = a <;> simp only [h0, hne, hra, ↓reduceDIte, ↓reduceIte]
  · intro c _ hc
    have hno : ∀ r, C r ≠ c := fun r hr => hc (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    rw [mkLevelVisStar_apply_not_mem hm lvl C V a hno]

theorem starVisSum_mkLevelVisStar_term {d m p0 p1 pg : ℕ} (hm : 1 ≤ m) {a0 : Fin p0 → ℕ}
    {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {lvl : Fin (2 * m + 1)} (htm : lvl.1 = 2 * m)
    {C : Fin d → Fin (d + 1)} (hC : Function.Injective C)
    (V : Fin d → ThreeBox a0 a1 g) (a : Fin d) (b : ThreeIdx p0 p1 pg) :
    starVisSum (mkLevelVisStar hm lvl C V a) b =
      ∑ r ∈ Finset.univ.erase a, visBoxVal (V r) b := by
  unfold starVisSum
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ.erase a).image C))]
  · rw [Finset.sum_image (fun x _ y _ h => hC h)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hra : r ≠ a := (Finset.mem_erase.mp hr).1
    have h0 : lvl.1 ≠ 0 := by omega
    rw [mkLevelVisStar_apply hm lvl hC V a r]
    simp only [h0, ↓reduceDIte]
    simp only [htm, hra, ↓reduceDIte, ↓reduceIte]
  · intro c _ hc
    by_cases hex : ∃ r : Fin d, C r = c
    · rcases hex with ⟨r, rfl⟩
      have hra : r = a := by
        by_contra hne
        exact hc (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩, rfl⟩)
      have h0 : lvl.1 ≠ 0 := by omega
      rw [mkLevelVisStar_apply hm lvl hC V a r]
      simp only [h0, ↓reduceDIte]
      simp only [htm, hra, ↓reduceDIte, ↓reduceIte]
    · push Not at hex
      rw [mkLevelVisStar_apply_not_mem hm lvl C V a hex]

theorem mkLevelVisStar_mem {d m p0 p1 pg : ℕ} (hm : 1 ≤ m) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {i : Bool}
    (lvl : Fin (2 * m + 1)) {C : Fin d → Fin (d + 1)} (hC : Function.Injective C)
    (V : Fin d → ThreeBox a0 a1 g) (a : Fin d)
    (hnt_adm : lvl.1 < 2 * m → VisAdmissible a0 a1 g (levelSide i lvl) (fun r => visBoxVal (V r)))
    (htm_adm : lvl.1 = 2 * m → ∀ b, (∑ r ∈ Finset.univ.erase a, visBoxVal (V r) b) ≤ ThreeTotal a0 a1 g b) :
    mkLevelVisStar hm lvl C V a ∈ partialVisStar d m a0 a1 g i := by
  have hfst : (mkLevelVisStar hm lvl C V a).1 = lvl := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c lvl' v h
    rw [hfst]
    by_cases hex : ∃ r : Fin d, C r = c
    · rcases hex with ⟨r, rfl⟩
      rw [mkLevelVisStar_apply hm lvl hC V a r] at h
      by_cases h0 : lvl.1 = 0
      · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at h
        left; have := congrArg Fin.val h.1; dsimp only at this; omega
      · simp only [h0, ↓reduceDIte] at h
        by_cases htm : lvl.1 = 2 * m
        · simp only [htm, ↓reduceDIte] at h
          by_cases hra : r = a
          · simp only [hra, ↓reduceIte] at h; cases h
          · simp only [hra, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            right; have := congrArg Fin.val h.1; dsimp only at this; omega
        · simp only [htm, ↓reduceDIte] at h
          by_cases hra : r = a
          · simp only [hra, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            left; have := congrArg Fin.val h.1; dsimp only at this; omega
          · simp only [hra, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            right; have := congrArg Fin.val h.1; dsimp only at this; omega
    · push Not at hex
      rw [mkLevelVisStar_apply_not_mem hm lvl C V a hex] at h; cases h
  · intro h0
    rw [hfst] at h0
    have hfwd : fwdColors (mkLevelVisStar hm lvl C V a) = Finset.univ.image C := by
      ext c; simp only [fwdColors, hfst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨lvl', v, h, _⟩
        by_contra hno; push Not at hno
        rw [mkLevelVisStar_apply_not_mem hm lvl C V a (fun r => hno r)] at h; cases h
      · rintro ⟨r, rfl⟩
        refine ⟨⟨1, by omega⟩, V r, ?_, by dsimp only; omega⟩
        rw [mkLevelVisStar_apply hm lvl hC V a r]; simp only [h0, ↓reduceDIte]
    have hbwd : bwdColors (mkLevelVisStar hm lvl C V a) = ∅ := by
      ext c; simp only [bwdColors, hfst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨lvl', v, _, heq⟩; omega
    rw [hfwd, hbwd, Finset.card_image_of_injective _ hC]; simp
  · intro hpos hlt
    rw [hfst] at hpos hlt
    have h0 : lvl.1 ≠ 0 := by omega
    have htm : lvl.1 ≠ 2 * m := by omega
    have hfwd : fwdColors (mkLevelVisStar hm lvl C V a) = {C a} := by
      ext c; simp only [fwdColors, hfst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨lvl', v, h, heq⟩
        by_cases hex : ∃ r : Fin d, C r = c
        · rcases hex with ⟨r, rfl⟩
          rw [mkLevelVisStar_apply hm lvl hC V a r] at h
          by_cases hra : r = a
          · subst hra; rfl
          · simp only [h0, htm, hra, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp only at this; omega
        · push Not at hex
          rw [mkLevelVisStar_apply_not_mem hm lvl C V a hex] at h; cases h
      · rintro rfl
        refine ⟨⟨lvl.1 + 1, by omega⟩, V a, ?_, rfl⟩
        rw [mkLevelVisStar_apply hm lvl hC V a a]; simp only [h0, htm, ↓reduceDIte, ↓reduceIte]
    have hbwd : bwdColors (mkLevelVisStar hm lvl C V a) = (Finset.univ.erase a).image C := by
      ext c; simp only [bwdColors, hfst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨lvl', v, h, heq⟩
        by_cases hex : ∃ r : Fin d, C r = c
        · rcases hex with ⟨r, rfl⟩
          rw [mkLevelVisStar_apply hm lvl hC V a r] at h
          by_cases hra : r = a
          · simp only [h0, htm, hra, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
            have := congrArg Fin.val h.1; dsimp only at this; omega
          · exact ⟨r, ⟨hra, trivial⟩, rfl⟩
        · push Not at hex
          rw [mkLevelVisStar_apply_not_mem hm lvl C V a hex] at h; cases h
      · rintro ⟨r, ⟨hra, _⟩, rfl⟩
        refine ⟨⟨lvl.1 - 1, by omega⟩, V r, ?_, by dsimp only; omega⟩
        rw [mkLevelVisStar_apply hm lvl hC V a r]; simp only [h0, htm, hra, ↓reduceDIte, ↓reduceIte]
    rw [hbwd, hfwd, Finset.card_image_of_injective _ hC]
    simp
  · intro htm
    rw [hfst] at htm
    have h0 : lvl.1 ≠ 0 := by omega
    have hfwd : fwdColors (mkLevelVisStar hm lvl C V a) = ∅ := by
      ext c; simp only [fwdColors, hfst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨lvl', _, _, heq⟩; have := lvl'.2; omega
    have hbwd : bwdColors (mkLevelVisStar hm lvl C V a) = (Finset.univ.erase a).image C := by
      ext c; simp only [bwdColors, hfst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨lvl', v, h, _⟩
        by_cases hex : ∃ r : Fin d, C r = c
        · rcases hex with ⟨r, rfl⟩
          rw [mkLevelVisStar_apply hm lvl hC V a r] at h
          simp only [h0, ↓reduceDIte] at h
          simp only [htm, ↓reduceDIte] at h
          by_cases hra : r = a
          · simp only [hra, ↓reduceIte] at h; cases h
          · exact ⟨r, ⟨hra, trivial⟩, rfl⟩
        · push Not at hex
          rw [mkLevelVisStar_apply_not_mem hm lvl C V a hex] at h; cases h
      · rintro ⟨r, ⟨hra, _⟩, rfl⟩
        refine ⟨⟨lvl.1 - 1, by omega⟩, V r, ?_, by dsimp only; omega⟩
        rw [mkLevelVisStar_apply hm lvl hC V a r]
        simp only [h0, ↓reduceDIte]
        simp only [htm, hra, ↓reduceDIte, ↓reduceIte]
    rw [hbwd, hfwd, Finset.card_image_of_injective _ hC]
    simp
  · intro hnt
    rw [hfst] at hnt ⊢
    have hadm := hnt_adm hnt
    have hsum : ∀ b, starVisSum (mkLevelVisStar hm lvl C V a) b = ∑ r : Fin d, visBoxVal (V r) b :=
      starVisSum_mkLevelVisStar_nonterm hm hnt hC V a
    refine ⟨fun r => by rw [hsum]; exact hadm.1 r, ?_⟩
    cases hs : levelSide i lvl with
    | false =>
      have h2 := hadm.2; rw [hs] at h2
      exact ⟨fun r => by rw [hsum]; exact h2.1 r, fun r => by rw [hsum]; exact h2.2 r⟩
    | true =>
      have h2 := hadm.2; rw [hs] at h2
      exact ⟨fun r => by rw [hsum]; exact h2.1 r, fun r => by rw [hsum]; exact h2.2 r⟩
  · intro htm b
    rw [hfst] at htm
    rw [starVisSum_mkLevelVisStar_term hm htm hC V a b]
    exact htm_adm htm b


end PartialForests
end Paper3
