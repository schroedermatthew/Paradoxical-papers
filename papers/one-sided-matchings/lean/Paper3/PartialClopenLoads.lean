import Paper3.Loads
import Paper3.PartialSpec

/-!
# Paper 3, §4.3: Positive clopen coordinate loads on the `T` and `U` partial forests
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace PartialForests
open TreeSpec BlockTreeSpec TableAlgebra

/-! ### Positive instructions on partial forests (§4.3) -/

/-- Zero out all edges touching a terminal (`isTerm`) on side `s`, preserving `ValidLoad`,
locality/Borelness, all nonterminal sums on side `s`, and decreasing sums on side `!s` (§4.3). -/
def zeroTermLoad {d : ℕ} (spec : TreeSpec d) (isTerm : spec.VType → Prop)
    (s : Bool) (ℓ : FullTree spec → spec.Col → ℕ) : FullTree spec → spec.Col → ℕ :=
  fun x c =>
    if (x.1.1 (RWord.single c)).1 = true ∧
      ¬ (isTerm (x.1.1 RWord.nil).2.1 ∧ spec.side (x.1.1 RWord.nil).2.1 = s) ∧
      ¬ (isTerm (x.1.1 (RWord.single c)).2.1 ∧ spec.side (x.1.1 (RWord.single c)).2.1 = s)
    then ℓ x c else 0

theorem zeroTermLoad_valid {d : ℕ} (spec : TreeSpec d) (isTerm : spec.VType → Prop)
    (s : Bool) {ℓ : FullTree spec → spec.Col → ℕ} (hvalid : spec.toColorGraph.ValidLoad ℓ) :
    spec.toColorGraph.ValidLoad (zeroTermLoad spec isTerm s ℓ) := by
  refine ⟨fun x c hnot => ?_, fun x c hact => ?_⟩
  · have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot
    simp [zeroTermLoad, hnot']
  · have hact' : (x.1.1 (RWord.single c)).1 = true := hact
    have hact'' : ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true :=
      spec.toColorGraph.stays c x hact
    have hstep_s : RWord.step c (RWord.single c) = RWord.nil := by
      rw [← RWord.step_nil c, RWord.step_invol]
    have hnil_turn : ((spec.fullTurn c x).1.1 RWord.nil).2.1 = (x.1.1 (RWord.single c)).2.1 := by
      rw [spec.fullTurn_val_of_active c hact']
      simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.step_nil]
    have hsing_turn : ((spec.fullTurn c x).1.1 (RWord.single c)).2.1 = (x.1.1 RWord.nil).2.1 := by
      rw [spec.fullTurn_val_of_active c hact']
      simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, hstep_s]
    have hsym : ℓ (spec.fullTurn c x) c = ℓ x c := hvalid.symm x c hact
    change zeroTermLoad spec isTerm s ℓ (spec.fullTurn c x) c =
      zeroTermLoad spec isTerm s ℓ x c
    simp only [zeroTermLoad, hact', hact'', hnil_turn, hsing_turn, hsym]
    by_cases h1 : isTerm (x.1.1 RWord.nil).2.1 ∧ spec.side (x.1.1 RWord.nil).2.1 = s <;>
    by_cases h2 : isTerm (x.1.1 (RWord.single c)).2.1 ∧ spec.side (x.1.1 (RWord.single c)).2.1 = s <;>
      simp [h1, h2]

theorem zeroTermLoad_lc {d : ℕ} (spec : TreeSpec d) (isTerm : spec.VType → Prop)
    (s : Bool) {ℓ : FullTree spec → spec.Col → ℕ} (hlc : IsLocallyConstant ℓ) :
    IsLocallyConstant (zeroTermLoad spec isTerm s ℓ) := by
  apply locallyConstant_pi
  intro c
  have hnil_cont : Continuous (fun x : FullTree spec => x.1.1 RWord.nil) :=
    (continuous_apply RWord.nil).comp (continuous_fst.comp continuous_subtypeVal)
  have hsing_cont : Continuous (fun x : FullTree spec => x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)
  have h0 : IsLocallyConstant (fun x : FullTree spec => (x.1.1 RWord.nil).2.1) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_fst.comp (continuous_snd.comp hnil_cont))
  have h1 : IsLocallyConstant (fun x : FullTree spec =>
      ((x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.1)) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_fst.comp hsing_cont).prodMk (continuous_fst.comp (continuous_snd.comp hsing_cont)))
  have hℓc : IsLocallyConstant (fun x : FullTree spec => ℓ x c) := hlc.comp fun f => f c
  exact ((h0.prodMk h1).prodMk hℓc).comp fun p =>
    if p.1.2.1 = true ∧
      ¬ (isTerm p.1.1 ∧ spec.side p.1.1 = s) ∧
      ¬ (isTerm p.1.2.2 ∧ spec.side p.1.2.2 = s)
    then p.2 else 0

theorem zeroTermLoad_nonterm_source {d : ℕ} (spec : TreeSpec d) (isTerm : spec.VType → Prop)
    (s : Bool) {ℓ : FullTree spec → spec.Col → ℕ} (hvalid : spec.toColorGraph.ValidLoad ℓ)
    {x : FullTree spec} (hxs : spec.side (x.1.1 RWord.nil).2.1 = s)
    (hnt : ¬ isTerm (x.1.1 RWord.nil).2.1) (c : spec.Col) :
    zeroTermLoad spec isTerm s ℓ x c = ℓ x c := by
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · have hbip : spec.side (x.1.1 (RWord.single c)).2.1 = !s := by
      have hst := x.2.1.2.2.2.2 RWord.nil x.2.1.1
      have hsc : (spec.bareStarAt x.1.1 RWord.nil).2 c =
          Sum.inr ((x.1.1 (RWord.single c)).2.1, (x.1.1 (RWord.nil.edgeWord c)).2.2.1) := by
        simp [TreeSpec.bareStarAt, RWord.neighbor_nil, hact]
      rw [spec.star_bipartite _ hst c _ _ hsc]
      exact congrArg Bool.not hxs
    have h1 : ¬ (isTerm (x.1.1 RWord.nil).2.1 ∧ spec.side (x.1.1 RWord.nil).2.1 = s) :=
      fun h => hnt h.1
    have h2 : ¬ (isTerm (x.1.1 (RWord.single c)).2.1 ∧ spec.side (x.1.1 (RWord.single c)).2.1 = s) :=
      fun h => by rw [hbip] at h; cases s <;> simp at h
    simp [zeroTermLoad, hact, h1, h2]
  · simp [zeroTermLoad, hact, hvalid.off x c hact]

theorem zeroTermLoad_term_source {d : ℕ} (spec : TreeSpec d) (isTerm : spec.VType → Prop)
    (s : Bool) (ℓ : FullTree spec → spec.Col → ℕ)
    {x : FullTree spec} (hxs : spec.side (x.1.1 RWord.nil).2.1 = s)
    (htm : isTerm (x.1.1 RWord.nil).2.1) (c : spec.Col) :
    zeroTermLoad spec isTerm s ℓ x c = 0 := by
  simp [zeroTermLoad, hxs, htm]

theorem zeroTermLoad_le {d : ℕ} (spec : TreeSpec d) (isTerm : spec.VType → Prop)
    (s : Bool) (ℓ : FullTree spec → spec.Col → ℕ) (x : FullTree spec) (c : spec.Col) :
    zeroTermLoad spec isTerm s ℓ x c ≤ ℓ x c := by
  unfold zeroTermLoad; split_ifs <;> omega

/-- Coordinate load reading visible vector coordinate `b : ThreeIdx p0 p1 pg` on `T`-space (§4.3). -/
def coordLoadT {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg)
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec) (c : Fin (d + 1)) : ℕ :=
  if (x.1.1 (RWord.single c)).1 = true then visBoxVal (x.1.1 (RWord.single c)).2.2.1 b else 0

/-- Coordinate load reading visible vector coordinate `b : ThreeIdx p0 p1 pg` on `U`-space (§4.3). -/
def coordLoadU {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg)
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) (c : Fin (d + 1)) : ℕ :=
  if (x.1.1 (RWord.single c)).1 = true then visBoxVal (x.1.1 (RWord.single c)).2.2.1.1 b else 0

theorem coordLoadT_valid {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg) :
    (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.toColorGraph.ValidLoad
      (coordLoadT hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) b) := by
  let spec := (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec
  refine ⟨fun x c hnot => by have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot; simp [coordLoadT, hnot'],
    fun x c hact => ?_⟩
  have hact' : (x.1.1 (RWord.single c)).1 = true := hact
  have hact'' : ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true := spec.toColorGraph.stays c x hact
  have hmark : ((spec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
    rw [spec.fullTurn_val_of_active c hact']
    simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
      show RWord.single c ≠ RWord.nil from fun h => by
        have := congrArg (fun u : RWord (Fin (d + 1)) => u.1.length) h; simp [RWord.single, RWord.nil] at this]
  change coordLoadT hd hm b (spec.fullTurn c x) c = coordLoadT hd hm b x c
  simp only [coordLoadT, hact', hact'', hmark]

theorem coordLoadT_lc {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg) :
    IsLocallyConstant (coordLoadT hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) b) := by
  apply locallyConstant_pi
  intro c
  have hc : Continuous (fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec =>
      x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)
  have h1 : Continuous (fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec =>
      ((x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.2.1)) :=
    (continuous_fst.comp hc).prodMk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc)))
  exact ((IsLocallyConstant.iff_continuous _).mpr h1).comp fun p => if p.1 = true then visBoxVal p.2 b else 0

theorem sum_coordLoadT_eq_starVisSum {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg)
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec) :
    (∑ c : Fin (d + 1), coordLoadT hd hm b x c) =
      starVisSum ((partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil) b := by
  refine Finset.sum_congr rfl fun c _ => ?_
  have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
    unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
  simp only [coordLoadT, TreeSpec.bareStarAt, RWord.neighbor_nil, hew]
  by_cases hact : (x.1.1 (RWord.single c)).1 = true <;> simp [hact]

theorem coordLoadU_valid {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg) :
    (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.toColorGraph.ValidLoad
      (coordLoadU hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) b) := by
  let spec := (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec
  refine ⟨fun x c hnot => by have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot; simp [coordLoadU, hnot'],
    fun x c hact => ?_⟩
  have hact' : (x.1.1 (RWord.single c)).1 = true := hact
  have hact'' : ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true := spec.toColorGraph.stays c x hact
  have hmark : ((spec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
    rw [spec.fullTurn_val_of_active c hact']
    simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
      show RWord.single c ≠ RWord.nil from fun h => by
        have := congrArg (fun u : RWord (Fin (d + 1)) => u.1.length) h; simp [RWord.single, RWord.nil] at this]
  change coordLoadU hd hm b (spec.fullTurn c x) c = coordLoadU hd hm b x c
  simp only [coordLoadU, hact', hact'', hmark]

theorem coordLoadU_lc {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg) :
    IsLocallyConstant (coordLoadU hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) b) := by
  apply locallyConstant_pi
  intro c
  have hc : Continuous (fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec =>
      x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)
  have h1 : Continuous (fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec =>
      ((x.1.1 (RWord.single c)).1, (x.1.1 (RWord.single c)).2.2.1.1)) :=
    (continuous_fst.comp hc).prodMk
      (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc))))
  exact ((IsLocallyConstant.iff_continuous _).mpr h1).comp fun p => if p.1 = true then visBoxVal p.2 b else 0

theorem sum_coordLoadU_eq_starVisSum {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} (b : ThreeIdx p0 p1 pg)
    (x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) :
    (∑ c : Fin (d + 1), coordLoadU hd hm b x c) =
      starVisSum ((partialBlockSpec d hd m hm a0 a1 g i).projStar
        ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)) b := by
  refine Finset.sum_congr rfl fun c _ => ?_
  have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
    unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
  simp only [coordLoadU, projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, hew]
  by_cases hact : (x.1.1 (RWord.single c)).1 = true <;> simp [hact]

/-- §4.3. Select the source block with its own length. -/
def sideGenerators {p0 p1 : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) :
    (s : Bool) → Fin (if s = false then p0 else p1) → ℕ
  | false => a0
  | true => a1

/-- The coordinate of a source generator in the concatenated visible vector. -/
def sideIndex (p0 p1 pg : ℕ) :
    (s : Bool) → Fin (if s = false then p0 else p1) → ThreeIdx p0 p1 pg
  | false => Sum.inl
  | true => fun r => Sum.inr (Sum.inl r)

/-- §4.3. On the unmarked T space, add unit loads and the chosen generator
coordinates. Every nonterminal source sends exactly k units, terminal sources send none,
and no vertex receives more than k. The three lists may have different lengths. -/
theorem exists_pos_clopen_load_T_of_generators {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) (i s : Bool)
    {k : ℕ} (hk : k ∈ AddSubmonoid.closure (insert d (Set.range (sideGenerators a0 a1 s)))) :
    let spec := (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec
    ∃ ℓ : FullTree spec → Fin (d + 1) → ℕ,
      spec.toColorGraph.ValidLoad ℓ ∧
      IsLocallyConstant ℓ ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
        ∑ c : Fin (d + 1), ℓ x c = k) ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
        ∀ c, ℓ x c = 0) ∧
      (∀ x, ∑ c : Fin (d + 1), ℓ x c ≤ k) := by
  intro spec
  obtain ⟨q, coeff, hk_eq⟩ := exists_generator_decomp (sideGenerators a0 a1 s) hk
  let raw : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
    q * spec.toColorGraph.unitLoad x c +
      ∑ r, coeff r * coordLoadT hd hm (sideIndex p0 p1 pg s r) x c
  have hraw_valid : spec.toColorGraph.ValidLoad raw := by
    refine ⟨fun x c hnot => ?_, fun x c hact => ?_⟩
    · simp only [raw, spec.toColorGraph.validLoad_unitLoad.off x c hnot, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun r _ => by rw [(coordLoadT_valid hd hm (sideIndex p0 p1 pg s r)).off x c hnot, mul_zero]
    · simp only [raw, spec.toColorGraph.validLoad_unitLoad.symm x c hact]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [(coordLoadT_valid hd hm (sideIndex p0 p1 pg s r)).symm x c hact]
  have hraw_lc : IsLocallyConstant raw := by
    apply locallyConstant_pi
    intro c
    have hu : IsLocallyConstant (fun x : FullTree spec => q * spec.toColorGraph.unitLoad x c) :=
      (spec.toColorGraph.locallyConstant_unitLoad.comp fun f => f c).comp (fun n => q * n)
    have hs : IsLocallyConstant (fun x : FullTree spec => ∑ r, coeff r * coordLoadT hd hm (sideIndex p0 p1 pg s r) x c) :=
      (locallyConstant_pi fun r : Fin (if s = false then p0 else p1) =>
        ((coordLoadT_lc hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) (sideIndex p0 p1 pg s r)).comp
          fun f => f c).comp (fun n => coeff r * n)).comp
        (fun f => ∑ r, f r)
    exact (hu.prodMk hs).comp fun p => p.1 + p.2
  have hraw_sum : ∀ x, ∑ c : Fin (d + 1), raw x c =
      q * (Finset.univ.filter fun c : Fin (d + 1) => (x.1.1 (RWord.single c)).1 = true).card +
      ∑ r, coeff r * starVisSum (spec.bareStarAt x.1.1 RWord.nil) (sideIndex p0 p1 pg s r) := fun x => by
    simp only [raw, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      have h1 : (∑ c : Fin (d + 1), spec.toColorGraph.unitLoad x c) =
          (Finset.univ.filter fun c : Fin (d + 1) => (x.1.1 (RWord.single c)).1 = true).card := by
        rw [show (∑ c : Fin (d + 1), spec.toColorGraph.unitLoad x c) =
            ∑ c : Fin (d + 1), if (x.1.1 (RWord.single c)).1 = true then 1 else 0 from
          Finset.sum_congr rfl fun c _ => by
            by_cases h : (x.1.1 (RWord.single c)).1 = true <;>
              simp [ColorGraph.unitLoad, TreeSpec.toColorGraph, h]]
        rw [Finset.sum_boole]; simp
      exact h1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, sum_coordLoadT_eq_starVisSum hd hm (sideIndex p0 p1 pg s r) x]
  have hact_eq_star : ∀ x : FullTree spec,
      (Finset.univ.filter fun c : Fin (d + 1) => (x.1.1 (RWord.single c)).1 = true) =
      (Finset.univ.filter fun c : Fin (d + 1) => ((spec.bareStarAt x.1.1 RWord.nil).2 c).isRight) := fun x => by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · simp [TreeSpec.bareStarAt, RWord.neighbor_nil, h]
    · simp [TreeSpec.bareStarAt, RWord.neighbor_nil, h]
  let isTerm : Fin (2 * m + 1) → Prop := fun lvl => lvl.1 = 2 * m
  let ℓ := zeroTermLoad spec isTerm s raw
  refine ⟨ℓ, zeroTermLoad_valid spec isTerm s hraw_valid,
    zeroTermLoad_lc spec isTerm s hraw_lc, ?_, ?_, ?_⟩
  · intro x hxs hnt
    have hEq : ∑ c : Fin (d + 1), ℓ x c = ∑ c : Fin (d + 1), raw x c :=
      Finset.sum_congr rfl fun c _ =>
        zeroTermLoad_nonterm_source spec isTerm s hraw_valid hxs (by simp [isTerm]; omega) c
    rw [hEq, hraw_sum x, hact_eq_star x]
    have hst := x.2.1.2.2.2.2 RWord.nil x.2.1.1
    rw [partialVisStar_card_nonterm hd hst hnt, hk_eq]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have h2 := (hst.2.2.2.2.1 hnt).2
    change match levelSide i (x.1.1 RWord.nil).2.1 with | false => _ | true => _ at h2
    cases s with
    | false =>
      have hxs' : levelSide i (x.1.1 RWord.nil).2.1 = false := hxs
      rw [hxs'] at h2; simpa [sideIndex, sideGenerators] using h2.1 r
    | true =>
      have hxs' : levelSide i (x.1.1 RWord.nil).2.1 = true := hxs
      rw [hxs'] at h2; simpa [sideIndex, sideGenerators] using h2.2 r
  · intro x hxs htm c
    exact zeroTermLoad_term_source spec isTerm s raw hxs htm c
  · intro x
    calc ∑ c : Fin (d + 1), ℓ x c
        ≤ ∑ c : Fin (d + 1), raw x c :=
          Finset.sum_le_sum fun c _ => zeroTermLoad_le spec isTerm s raw x c
      _ = q * (Finset.univ.filter fun c : Fin (d + 1) => ((spec.bareStarAt x.1.1 RWord.nil).2 c).isRight).card +
          ∑ r, coeff r * starVisSum (spec.bareStarAt x.1.1 RWord.nil) (sideIndex p0 p1 pg s r) := by
          rw [hraw_sum x, hact_eq_star x]
      _ ≤ q * d + ∑ r, coeff r * sideGenerators a0 a1 s r := by
          have hst := x.2.1.2.2.2.2 RWord.nil x.2.1.1
          have hdeg : (Finset.univ.filter fun c : Fin (d + 1) => ((spec.bareStarAt x.1.1 RWord.nil).2 c).isRight).card ≤ d :=
            (spec.star_deg _ hst).2
          refine Nat.add_le_add (Nat.mul_le_mul_left q hdeg) (Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ ?_)
          by_cases hnt : (x.1.1 RWord.nil).2.1.1 < 2 * m
          · have h2 := (hst.2.2.2.2.1 hnt).2
            change match levelSide i (x.1.1 RWord.nil).2.1 with | false => _ | true => _ at h2
            cases s with
            | false =>
              cases hl : levelSide i (x.1.1 RWord.nil).2.1 with
              | false => rw [hl] at h2; simpa [sideIndex, sideGenerators] using (h2.1 r).le
              | true => rw [hl] at h2; simpa [sideIndex, sideGenerators] using h2.1 r
            | true =>
              cases hl : levelSide i (x.1.1 RWord.nil).2.1 with
              | false => rw [hl] at h2; simpa [sideIndex, sideGenerators] using h2.2 r
              | true => rw [hl] at h2; simpa [sideIndex, sideGenerators] using (h2.2 r).le
          · have htm : (x.1.1 RWord.nil).2.1.1 = 2 * m := by have := (x.1.1 RWord.nil).2.1.2; omega
            have hle := hst.2.2.2.2.2 htm (sideIndex p0 p1 pg s r)
            cases s <;> simpa [sideIndex, sideGenerators, ThreeTotal, visTotal] using hle
      _ = k := hk_eq.symm

/-- §4.3 specialized to the residue representatives used in the §8 assembly. -/
theorem exists_pos_clopen_load_T {d m pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {D0 D1 : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (g : Fin pg → ℕ) (i s : Bool)
    {k : ℕ} (hk : k ∈ (if s = false then D0 else D1)) :
    let spec := (partialBlockSpec d hd m hm (genVec d D0) (genVec d D1) g i).visTreeSpec
    ∃ ℓ : FullTree spec → Fin (d + 1) → ℕ,
      spec.toColorGraph.ValidLoad ℓ ∧
      IsLocallyConstant ℓ ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
        ∑ c : Fin (d + 1), ℓ x c = k) ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
        ∀ c, ℓ x c = 0) ∧
      (∀ x, ∑ c : Fin (d + 1), ℓ x c ≤ k) := by
  apply exists_pos_clopen_load_T_of_generators hd hm (genVec d D0) (genVec d D1) g i s
  cases s
  · change k ∈ AddSubmonoid.closure (insert d (Set.range (genVec d D0)))
    rw [closure_genVec_eq (by omega) hd0]
    exact hk
  · change k ∈ AddSubmonoid.closure (insert d (Set.range (genVec d D1)))
    rw [closure_genVec_eq (by omega) hd1]
    exact hk

/-- §4.3. On the marked U space, add unit loads and the chosen generator
coordinates. Every nonterminal source sends exactly k units, terminal sources send none,
and no vertex receives more than k. The three lists may have different lengths. -/
theorem exists_pos_clopen_load_U_of_generators {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) (i s : Bool)
    {k : ℕ} (hk : k ∈ AddSubmonoid.closure (insert d (Set.range (sideGenerators a0 a1 s)))) :
    let spec := (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec
    ∃ ℓ : FullTree spec → Fin (d + 1) → ℕ,
      spec.toColorGraph.ValidLoad ℓ ∧
      IsLocallyConstant ℓ ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
        ∑ c : Fin (d + 1), ℓ x c = k) ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
        ∀ c, ℓ x c = 0) ∧
      (∀ x, ∑ c : Fin (d + 1), ℓ x c ≤ k) := by
  intro spec
  let bspec := partialBlockSpec d hd m hm a0 a1 g i
  obtain ⟨q, coeff, hk_eq⟩ := exists_generator_decomp (sideGenerators a0 a1 s) hk
  let raw : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
    q * spec.toColorGraph.unitLoad x c +
      ∑ r, coeff r * coordLoadU hd hm (sideIndex p0 p1 pg s r) x c
  have hraw_valid : spec.toColorGraph.ValidLoad raw := by
    refine ⟨fun x c hnot => ?_, fun x c hact => ?_⟩
    · simp only [raw, spec.toColorGraph.validLoad_unitLoad.off x c hnot, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun r _ => by rw [(coordLoadU_valid hd hm (sideIndex p0 p1 pg s r)).off x c hnot, mul_zero]
    · simp only [raw, spec.toColorGraph.validLoad_unitLoad.symm x c hact]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [(coordLoadU_valid hd hm (sideIndex p0 p1 pg s r)).symm x c hact]
  have hraw_lc : IsLocallyConstant raw := by
    apply locallyConstant_pi
    intro c
    have hu : IsLocallyConstant (fun x : FullTree spec => q * spec.toColorGraph.unitLoad x c) :=
      (spec.toColorGraph.locallyConstant_unitLoad.comp fun f => f c).comp (fun n => q * n)
    have hs : IsLocallyConstant (fun x : FullTree spec => ∑ r, coeff r * coordLoadU hd hm (sideIndex p0 p1 pg s r) x c) :=
      (locallyConstant_pi fun r : Fin (if s = false then p0 else p1) =>
        ((coordLoadU_lc hd hm (a0 := a0) (a1 := a1) (g := g) (i := i) (sideIndex p0 p1 pg s r)).comp
          fun f => f c).comp (fun n => coeff r * n)).comp
        (fun f => ∑ r, f r)
    exact (hu.prodMk hs).comp fun p => p.1 + p.2
  have hraw_sum : ∀ x, ∑ c : Fin (d + 1), raw x c =
      q * (Finset.univ.filter fun c : Fin (d + 1) => (x.1.1 (RWord.single c)).1 = true).card +
      ∑ r, coeff r * starVisSum (bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)) (sideIndex p0 p1 pg s r) := fun x => by
    simp only [raw, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      have h1 : (∑ c : Fin (d + 1), spec.toColorGraph.unitLoad x c) =
          (Finset.univ.filter fun c : Fin (d + 1) => (x.1.1 (RWord.single c)).1 = true).card := by
        rw [show (∑ c : Fin (d + 1), spec.toColorGraph.unitLoad x c) =
            ∑ c : Fin (d + 1), if (x.1.1 (RWord.single c)).1 = true then 1 else 0 from
          Finset.sum_congr rfl fun c _ => by
            by_cases h : (x.1.1 (RWord.single c)).1 = true <;>
              simp [ColorGraph.unitLoad, TreeSpec.toColorGraph, h]]
        rw [Finset.sum_boole]; simp
      exact h1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, sum_coordLoadU_eq_starVisSum hd hm (sideIndex p0 p1 pg s r) x]
  have hact_eq_star : ∀ x : FullTree spec,
      (Finset.univ.filter fun c : Fin (d + 1) => (x.1.1 (RWord.single c)).1 = true) =
      (Finset.univ.filter fun c : Fin (d + 1) => ((bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)).2 c).isRight) := fun x => by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · rcases hx : (x.1.1 (RWord.nil.edgeWord c)).2.2.1 with ⟨v, km⟩
      simp [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, h, hx]
    · simp [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil, h]
  let isTerm : Fin (2 * m + 1) → Prop := fun lvl => lvl.1 = 2 * m
  let ℓ := zeroTermLoad spec isTerm s raw
  refine ⟨ℓ, zeroTermLoad_valid spec isTerm s hraw_valid,
    zeroTermLoad_lc spec isTerm s hraw_lc, ?_, ?_, ?_⟩
  · intro x hxs hnt
    have hEq : ∑ c : Fin (d + 1), ℓ x c = ∑ c : Fin (d + 1), raw x c :=
      Finset.sum_congr rfl fun c _ =>
        zeroTermLoad_nonterm_source spec isTerm s hraw_valid hxs (by simp [isTerm]; omega) c
    rw [hEq, hraw_sum x, hact_eq_star x]
    have hst := (x.2.1.2.2.2.2 RWord.nil x.2.1.1).1
    rw [partialVisStar_card_nonterm hd hst hnt, hk_eq]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have h2 := (hst.2.2.2.2.1 hnt).2
    change match levelSide i (x.1.1 RWord.nil).2.1 with | false => _ | true => _ at h2
    cases s with
    | false =>
      have hxs' : levelSide i (x.1.1 RWord.nil).2.1 = false := hxs
      rw [hxs'] at h2; simpa [sideIndex, sideGenerators] using h2.1 r
    | true =>
      have hxs' : levelSide i (x.1.1 RWord.nil).2.1 = true := hxs
      rw [hxs'] at h2; simpa [sideIndex, sideGenerators] using h2.2 r
  · intro x hxs htm c
    exact zeroTermLoad_term_source spec isTerm s raw hxs htm c
  · intro x
    calc ∑ c : Fin (d + 1), ℓ x c
        ≤ ∑ c : Fin (d + 1), raw x c :=
          Finset.sum_le_sum fun c _ => zeroTermLoad_le spec isTerm s raw x c
      _ = q * (Finset.univ.filter fun c : Fin (d + 1) => ((bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)).2 c).isRight).card +
          ∑ r, coeff r * starVisSum (bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)) (sideIndex p0 p1 pg s r) := by
          rw [hraw_sum x, hact_eq_star x]
      _ ≤ q * d + ∑ r, coeff r * sideGenerators a0 a1 s r := by
          have hst := (x.2.1.2.2.2.2 RWord.nil x.2.1.1).1
          have hdeg : (Finset.univ.filter fun c : Fin (d + 1) =>
              ((bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)).2 c).isRight).card ≤ d :=
            (bspec.visStar_deg _ hst).2
          refine Nat.add_le_add (Nat.mul_le_mul_left q hdeg) (Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ ?_)
          by_cases hnt : (x.1.1 RWord.nil).2.1.1 < 2 * m
          · have h2 := (hst.2.2.2.2.1 hnt).2
            change match levelSide i (x.1.1 RWord.nil).2.1 with | false => _ | true => _ at h2
            cases s with
            | false =>
              cases hl : levelSide i (x.1.1 RWord.nil).2.1 with
              | false => rw [hl] at h2; simpa [sideIndex, sideGenerators] using (h2.1 r).le
              | true => rw [hl] at h2; simpa [sideIndex, sideGenerators] using h2.1 r
            | true =>
              cases hl : levelSide i (x.1.1 RWord.nil).2.1 with
              | false => rw [hl] at h2; simpa [sideIndex, sideGenerators] using h2.2 r
              | true => rw [hl] at h2; simpa [sideIndex, sideGenerators] using (h2.2 r).le
          · have htm : (x.1.1 RWord.nil).2.1.1 = 2 * m := by have := (x.1.1 RWord.nil).2.1.2; omega
            have hle := hst.2.2.2.2.2 htm (sideIndex p0 p1 pg s r)
            cases s <;> simpa [sideIndex, sideGenerators, ThreeTotal, visTotal] using hle
      _ = k := hk_eq.symm

/-- §4.3 specialized to the residue representatives used in the §8 assembly. -/
theorem exists_pos_clopen_load_U {d m pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {D0 D1 : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (g : Fin pg → ℕ) (i s : Bool)
    {k : ℕ} (hk : k ∈ (if s = false then D0 else D1)) :
    let spec := (partialBlockSpec d hd m hm (genVec d D0) (genVec d D1) g i).kTreeSpec
    ∃ ℓ : FullTree spec → Fin (d + 1) → ℕ,
      spec.toColorGraph.ValidLoad ℓ ∧
      IsLocallyConstant ℓ ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
        ∑ c : Fin (d + 1), ℓ x c = k) ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
        ∀ c, ℓ x c = 0) ∧
      (∀ x, ∑ c : Fin (d + 1), ℓ x c ≤ k) := by
  apply exists_pos_clopen_load_U_of_generators hd hm (genVec d D0) (genVec d D1) g i s
  cases s
  · change k ∈ AddSubmonoid.closure (insert d (Set.range (genVec d D0)))
    rw [closure_genVec_eq (by omega) hd0]
    exact hk
  · change k ∈ AddSubmonoid.closure (insert d (Set.range (genVec d D1)))
    rw [closure_genVec_eq (by omega) hd1]
    exact hk

end PartialForests
end Paper3
