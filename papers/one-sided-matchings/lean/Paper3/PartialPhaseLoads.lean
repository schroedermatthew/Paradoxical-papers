import Paper3.PartialClopenLoads

/-!
# Paper 3, §4.3: Borel phase loads on the `U` partial forests
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace PartialForests
open TreeSpec BlockTreeSpec TableAlgebra

/-- Raw `KMark.phase = 0` unit load on a `U`-space (`kTreeSpec`), giving `1` on the unique
phase-`0` incident edge at every nonterminal and `≤ 1` at every terminal (§4.3). -/
def phaseLoadU {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool}
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) (c : Fin (d + 1)) : ℕ :=
  if (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0 then 1 else 0

theorem phaseLoadU_valid {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} :
    (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.toColorGraph.ValidLoad
      (phaseLoadU hd hm (a0 := a0) (a1 := a1) (g := g) (i := i)) := by
  let spec := (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec
  refine ⟨fun x c hnot => by have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot; simp [phaseLoadU, hnot'],
    fun x c hact => ?_⟩
  have hact' : (x.1.1 (RWord.single c)).1 = true := hact
  have hact'' : ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true := spec.toColorGraph.stays c x hact
  have hmark : ((spec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
    rw [spec.fullTurn_val_of_active c hact']
    simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
      show RWord.single c ≠ RWord.nil from fun h => by
        have := congrArg (fun u : RWord (Fin (d + 1)) => u.1.length) h; simp [RWord.single, RWord.nil] at this]
  change phaseLoadU hd hm (spec.fullTurn c x) c = phaseLoadU hd hm x c
  simp only [phaseLoadU, hact', hact'', hmark]

theorem phaseLoadU_sum_nonterm {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool}
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec)
    (hnt : (x.1.1 RWord.nil).2.1.1 < 2 * m) :
    ∑ c : Fin (d + 1), phaseLoadU hd hm x c = 1 := by
  let bspec := partialBlockSpec d hd m hm a0 a1 g i
  let spec := bspec.kTreeSpec
  have hstar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
  obtain ⟨v, pos, hpos_inj, hpos_shift⟩ := hstar.2
  obtain ⟨r0, hr0_zero, hr0_uniq⟩ := KMark.existsUnique_phase_zero v
  let Act : Finset (Fin (d + 1)) := Finset.univ.filter fun c => (x.1.1 (RWord.single c)).1 = true
  have hAct_eq : Act = Finset.univ.filter fun c =>
      ((bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)).2 c).isRight := by
    ext c; simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · rcases hx : (x.1.1 (RWord.nil.edgeWord c)).2.2.1 with ⟨v, km⟩
      simp [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, h, hx]
    · simp [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, h]
  have hAct_card : Act.card = d := by rw [hAct_eq]; exact partialVisStar_card_nonterm hd hstar.1 hnt
  have hpos_injOn : Set.InjOn pos Act := fun c₁ hc₁ c₂ hc₂ heq => by
    by_contra hne
    have h1 : ((spec.bareStarAt x.1.1 RWord.nil).2 c₁).isRight = true := by
      simp [TreeSpec.bareStarAt, RWord.neighbor_nil, (Finset.mem_filter.mp hc₁).2]
    have h2 : ((spec.bareStarAt x.1.1 RWord.nil).2 c₂).isRight = true := by
      simp [TreeSpec.bareStarAt, RWord.neighbor_nil, (Finset.mem_filter.mp hc₂).2]
    exact hpos_inj c₁ c₂ h1 h2 hne heq
  have himg : Act.image pos = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hpos_injOn, hAct_card]; simp
  obtain ⟨c0, hc0_act, hc0_pos⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ r0)
  have hmark_eq : ∀ c ∈ Act, (x.1.1 (RWord.single c)).2.2.1.2 = KMark.shift^[((pos c).1)] v := fun c hc => by
    have hact_c : (x.1.1 (RWord.single c)).1 = true := (Finset.mem_filter.mp hc).2
    have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    have hm' : (spec.bareStarAt x.1.1 RWord.nil).2 c =
        Sum.inr ((x.1.1 (RWord.single c)).2.1, (x.1.1 (RWord.single c)).2.2.1) := by
      simp only [TreeSpec.bareStarAt, RWord.neighbor_nil, hact_c, ↓reduceIte, hew]
    exact hpos_shift c _ _ _ hm'
  have hphase_iff : ∀ c : Fin (d + 1),
      ((x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0) ↔ c = c0 := by
    intro c
    constructor
    · rintro ⟨hc_act, hph⟩
      have hcA : c ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_act⟩
      rw [hmark_eq c hcA] at hph
      exact hpos_injOn hcA hc0_act ((hr0_uniq (pos c) hph).trans hc0_pos.symm)
    · rintro rfl
      refine ⟨(Finset.mem_filter.mp hc0_act).2, ?_⟩
      rw [hmark_eq c hc0_act, hc0_pos]; exact hr0_zero
  have hsum : (∑ c : Fin (d + 1), phaseLoadU hd hm x c) = ∑ c : Fin (d + 1), if c = c0 then 1 else 0 :=
    Finset.sum_congr rfl fun c _ => by simp only [phaseLoadU, hphase_iff c]
  rw [hsum]; simp

theorem phaseLoadU_sum_le_one {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool}
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) :
    ∑ c : Fin (d + 1), phaseLoadU hd hm x c ≤ 1 := by
  let bspec := partialBlockSpec d hd m hm a0 a1 g i
  let spec := bspec.kTreeSpec
  have hstar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
  obtain ⟨v, pos, hpos_inj, hpos_shift⟩ := hstar.2
  obtain ⟨r0, _, hr0_uniq⟩ := KMark.existsUnique_phase_zero v
  let S : Finset (Fin (d + 1)) := Finset.univ.filter fun c =>
    (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0
  have hsum : (∑ c : Fin (d + 1), phaseLoadU hd hm x c) = S.card := by
    unfold phaseLoadU S
    rw [Finset.sum_boole]
    simp
  rw [hsum]
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
  have h1 := (Finset.mem_filter.mp hc₁).2
  have h2 := (Finset.mem_filter.mp hc₂).2
  have hew (c : Fin (d + 1)) : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
    unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
  have hm1 : (x.1.1 (RWord.single c₁)).2.2.1.2 = KMark.shift^[((pos c₁).1)] v :=
    hpos_shift c₁ _ (x.1.1 (RWord.single c₁)).2.2.1.1 (x.1.1 (RWord.single c₁)).2.2.1.2
      (by simp only [TreeSpec.bareStarAt, RWord.neighbor_nil, h1.1, ↓reduceIte, hew c₁]; rfl)
  have hm2 : (x.1.1 (RWord.single c₂)).2.2.1.2 = KMark.shift^[((pos c₂).1)] v :=
    hpos_shift c₂ _ (x.1.1 (RWord.single c₂)).2.2.1.1 (x.1.1 (RWord.single c₂)).2.2.1.2
      (by simp only [TreeSpec.bareStarAt, RWord.neighbor_nil, h2.1, ↓reduceIte, hew c₂]; rfl)
  have hp1 : pos c₁ = r0 := hr0_uniq (pos c₁) (by dsimp only; rw [← hm1]; exact h1.2)
  have hp2 : pos c₂ = r0 := hr0_uniq (pos c₂) (by dsimp only; rw [← hm2]; exact h2.2)
  by_contra hne
  have hr1 : ((spec.bareStarAt x.1.1 RWord.nil).2 c₁).isRight = true := by
    simp [TreeSpec.bareStarAt, RWord.neighbor_nil, h1.1]
  have hr2 : ((spec.bareStarAt x.1.1 RWord.nil).2 c₂).isRight = true := by
    simp [TreeSpec.bareStarAt, RWord.neighbor_nil, h2.1]
  exact hpos_inj c₁ c₂ hr1 hr2 hne (hp1.trans hp2.symm)

theorem phaseLoadU_borel {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool}
    [MeasurableSpace (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec)]
    [BorelSpace (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec)] :
    IsBorelMap (phaseLoadU hd hm (a0 := a0) (a1 := a1) (g := g) (i := i)) := by
  let spec := (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec
  apply isBorelMap_pi
  intro c
  have hcont_act : Continuous (fun x : FullTree spec => (x.1.1 (RWord.single c)).1) :=
    continuous_fst.comp ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal))
  have hcont_mark : Continuous (fun x : FullTree spec => (x.1.1 (RWord.single c)).2.2.1.2) :=
    continuous_snd.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
      ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)))
  have hS_meas : MeasurableSet {x : FullTree spec | (x.1.1 (RWord.single c)).1 = true ∧
      KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} := by
    have h1 : MeasurableSet {x : FullTree spec | (x.1.1 (RWord.single c)).1 = true} :=
      (isClosed_eq hcont_act continuous_const).measurableSet
    let : MeasurableSpace (KMark d) := borel (KMark d)
    have : BorelSpace (KMark d) := ⟨rfl⟩
    exact h1.inter ((KMark.isBorelMap_phase 0).preimage hcont_mark.measurable)
  intro n
  by_cases hn1 : n = 1
  · subst hn1
    have hEq : (fun x : FullTree spec => phaseLoadU hd hm x c) ⁻¹' {1} =
        {x : FullTree spec | (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} := by
      ext x; simp [phaseLoadU]
    rw [hEq]; exact hS_meas
  · by_cases hn0 : n = 0
    · subst hn0
      have hEq : (fun x : FullTree spec => phaseLoadU hd hm x c) ⁻¹' {0} =
          {x : FullTree spec | (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ := by
        ext x; simp [phaseLoadU]
      rw [hEq]; exact hS_meas.compl
    · have hEq : (fun x : FullTree spec => phaseLoadU hd hm x c) ⁻¹' {n} = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, phaseLoadU]
        split_ifs <;> omega
      rw [hEq]; exact MeasurableSet.empty

/-- **§4.3 (positive Borel one-sided loads on `U`-space for EVERY `k : ℕ`)**: scaling `phaseLoadU`
by `k` and zeroing out terminal sources gives a Borel valid load covering all nonterminals on
side `s` for arbitrary `k : ℕ`. -/
def borelPhaseLoadU {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (s : Bool) (k : ℕ) :
    FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec → Fin (d + 1) → ℕ :=
  zeroTermLoad (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec (fun lvl => lvl.1 = 2 * m) s
    (fun x c => k * phaseLoadU hd hm x c)

theorem borelPhaseLoadU_valid {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (s : Bool) (k : ℕ) :
    (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.toColorGraph.ValidLoad
      (borelPhaseLoadU hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) s k) := by
  apply zeroTermLoad_valid
  exact ⟨fun x c hnot => by rw [(phaseLoadU_valid hd hm).off x c hnot, mul_zero],
    fun x c hact => by rw [(phaseLoadU_valid hd hm).symm x c hact]⟩

theorem borelPhaseLoadU_borel {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool}
    [MeasurableSpace (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec)]
    [BorelSpace (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec)]
    (s : Bool) (k : ℕ) :
    IsBorelMap (borelPhaseLoadU hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) s k) := by
  let spec := (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec
  apply isBorelMap_pi
  intro c
  have hnil_cont : Continuous (fun x : FullTree spec => x.1.1 RWord.nil) :=
    (continuous_apply RWord.nil).comp (continuous_fst.comp continuous_subtypeVal)
  have hsing_cont : Continuous (fun x : FullTree spec => x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)
  have h1 : IsLocallyConstant (fun x : FullTree spec =>
      ((x.1.1 RWord.nil).2.1, (x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.1)) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_fst.comp (continuous_snd.comp hnil_cont)).prodMk
        ((continuous_fst.comp hsing_cont).prodMk
          (continuous_fst.comp (continuous_snd.comp hsing_cont))))
  have h2 : IsBorelMap (fun x : FullTree spec => k * phaseLoadU hd hm x c) :=
    (phaseLoadU_borel hd hm (a0 := a0) (a1 := a1) (g := g) (i := i)).comp_of_lc (fun f => k * f c)
  have hpair : IsBorelMap (fun x : FullTree spec =>
      (((x.1.1 RWord.nil).2.1, (x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.1),
        k * phaseLoadU hd hm x c)) := by
    rintro ⟨a, b⟩
    have hpre : (fun x : FullTree spec =>
        (((x.1.1 RWord.nil).2.1, (x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.1),
          k * phaseLoadU hd hm x c)) ⁻¹' {(a, b)} =
        ((fun x : FullTree spec => ((x.1.1 RWord.nil).2.1, (x.1.1 (RWord.single c)).1,
          (x.1.1 (RWord.single c)).2.1)) ⁻¹' {a}) ∩ ((fun x : FullTree spec => k * phaseLoadU hd hm x c) ⁻¹' {b}) := by
      ext x; simp
    rw [hpre]
    exact (IsBorelMap.of_lc h1 a).inter (h2 b)
  have hEq : (fun x : FullTree spec => borelPhaseLoadU hd hm s k x c) =
      (fun p : (Fin (2 * m + 1) × Bool × Fin (2 * m + 1)) × ℕ =>
        if p.1.2.1 = true ∧
          ¬ (p.1.1.1 = 2 * m ∧ levelSide i p.1.1 = s) ∧
          ¬ (p.1.2.2.1 = 2 * m ∧ levelSide i p.1.2.2 = s)
        then p.2 else 0) ∘
      (fun x : FullTree spec =>
        (((x.1.1 RWord.nil).2.1, (x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.1),
          k * phaseLoadU hd hm x c)) := by
    funext x
    simp [borelPhaseLoadU, zeroTermLoad]
  rw [hEq]
  exact hpair.comp_of_lc _

theorem borelPhaseLoadU_props {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (s : Bool) (k : ℕ) :
    let spec := (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec
    (∀ x : FullTree spec, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), borelPhaseLoadU hd hm s k x c = k) ∧
    (∀ x : FullTree spec, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, borelPhaseLoadU hd hm s k x c = 0) ∧
    (∀ x : FullTree spec, ∑ c : Fin (d + 1), borelPhaseLoadU hd hm s k x c ≤ k) := by
  intro spec
  have hraw_valid : spec.toColorGraph.ValidLoad (fun x c => k * phaseLoadU hd hm x c) :=
    ⟨fun x c hnot => by rw [(phaseLoadU_valid hd hm).off x c hnot, mul_zero],
      fun x c hact => by rw [(phaseLoadU_valid hd hm).symm x c hact]⟩
  refine ⟨fun x hxs hnt => ?_, fun x hxs htm c => ?_, fun x => ?_⟩
  · have hEq : ∑ c : Fin (d + 1), borelPhaseLoadU hd hm s k x c =
        ∑ c : Fin (d + 1), k * phaseLoadU hd hm x c :=
      Finset.sum_congr rfl fun c _ =>
        zeroTermLoad_nonterm_source spec (fun lvl => lvl.1 = 2 * m) s hraw_valid hxs (by omega) c
    rw [hEq, ← Finset.mul_sum, phaseLoadU_sum_nonterm hd hm x hnt, mul_one]
  · exact zeroTermLoad_term_source spec (fun lvl => lvl.1 = 2 * m) s _ hxs htm c
  · calc ∑ c : Fin (d + 1), borelPhaseLoadU hd hm s k x c
        ≤ ∑ c : Fin (d + 1), k * phaseLoadU hd hm x c :=
          Finset.sum_le_sum fun c _ => zeroTermLoad_le spec (fun lvl => lvl.1 = 2 * m) s _ x c
      _ = k * ∑ c : Fin (d + 1), phaseLoadU hd hm x c := (Finset.mul_sum _ _ _).symm
      _ ≤ k * 1 := Nat.mul_le_mul_left k (phaseLoadU_sum_le_one hd hm x)
      _ = k := mul_one k


end PartialForests
end Paper3
