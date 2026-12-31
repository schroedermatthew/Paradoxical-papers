import Paper3.Thm1ClopenPerf
import Paper3.FSigmaBaire

/-!
# Paper 3, §8.3: `U_lim`/`U_pt` decomposition and relative local constancy of combined loads
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Theorem1

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly TableAlgebra

section SpectraVerification

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
variable (AF : AssembledForest hd hm aT0 aT1 aU0 aU1 g)

section ConcreteParams

variable {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1)
variable (AFm : AssembledForest hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M))

/-! ### 5. §8.3 Baire Class 1 Attainment (`B_s(G) = baireSide`, `B(G) = bairePerfect`) -/

section BaireOneAttainment

/-- A vertex `x` of a `U`-space (`kTreeSpec`) lies in the closed limit-orbit set `U_lim` if some
active root edge has its `KMark d` in `KMark.limOrbit d` (§8.3). -/
def isLimU {i : Bool} (x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec) : Prop :=
  ∃ c : Fin (d + 1), (x.1.1 (RWord.single c)).1 = true ∧ (x.1.1 (RWord.single c)).2.2.1.2 ∈ KMark.limOrbit d

theorem isClosed_isLimU (i : Bool) :
    IsClosed {x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec | isLimU hd hm x} := by
  let spec := (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec
  have hEq : {x : FullTree spec | isLimU hd hm x} =
      ⋃ c : Fin (d + 1), ({x : FullTree spec | (x.1.1 (RWord.single c)).1 = true} ∩
        {x : FullTree spec | (x.1.1 (RWord.single c)).2.2.1.2 ∈ KMark.limOrbit d}) := by
    ext x; simp only [isLimU, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [hEq]
  refine isClosed_iUnion_of_finite fun c => ?_
  have h1 : Continuous (fun x : FullTree spec => x.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp (continuous_subtypeVal : Continuous (fun x : FullTree spec => x.1)))
  have hact : Continuous (fun x : FullTree spec => (x.1.1 (RWord.single c)).1) := continuous_fst.comp h1
  have hkm : Continuous (fun x : FullTree spec => (x.1.1 (RWord.single c)).2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp h1)))
  exact (isClosed_eq hact continuous_const).inter ((KMark.isClosed_limOrbit (d := d)).preimage hkm)

/-- `KMark.shift` preserves membership in `KMark.limOrbit d`. -/
theorem kmark_shift_iterate_mem_limOrbit (v : KMark d) (n : ℕ) :
    (KMark.shift (d := d))^[n] v ∈ KMark.limOrbit d ↔ v ∈ KMark.limOrbit d := by
  cases v with
  | pt k =>
    have hpt : ∀ m : ℕ, (KMark.shift (d := d))^[m] (KMark.pt k) = KMark.pt (k + m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih]; change KMark.pt _ = _; congr 1; push_cast; ring
    rw [hpt n]
    simp only [KMark.limOrbit, Set.mem_range]
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | lim j =>
    rw [KMark.shift_iterate_lim]
    simp only [KMark.limOrbit, Set.mem_range]
    exact ⟨fun _ => ⟨j, rfl⟩, fun _ => ⟨j + Fin.ofNat d n, rfl⟩⟩

/-- Every active root edge of `x` lies in `KMark.limOrbit d` iff `isLimU x` (§8.3). -/
theorem isLimU_iff_active_edge {i : Bool}
    (x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec)
    {c : Fin (d + 1)} (hact : (x.1.1 (RWord.single c)).1 = true) :
    isLimU hd hm x ↔ (x.1.1 (RWord.single c)).2.2.1.2 ∈ KMark.limOrbit d := by
  let spec := (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec
  obtain ⟨v, pos, _, hshift⟩ := (x.2.1.2.2.2.2 RWord.nil x.2.1.1).2
  have hmk : ∀ c', (x.1.1 (RWord.single c')).1 = true →
      (x.1.1 (RWord.single c')).2.2.1.2 = (KMark.shift (d := d))^[pos c'] v := fun c' hc' => by
    have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c' = RWord.single c' := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    exact hshift c' _ _ _ (by simp only [TreeSpec.bareStarAt, RWord.neighbor_nil, hc', ↓reduceIte, hew]; rfl)
  constructor
  · rintro ⟨c', hc', hlim'⟩
    rw [hmk c' hc', kmark_shift_iterate_mem_limOrbit] at hlim'
    rw [hmk c hact, kmark_shift_iterate_mem_limOrbit]; exact hlim'
  · intro hlim; exact ⟨c, hact, hlim⟩

/-- `isLimU` is invariant under every `fullTurn c` (§8.3)! -/
theorem isLimU_fullTurn_iff {i : Bool} (c : Fin (d + 1))
    (x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec) :
    isLimU hd hm ((partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec.fullTurn c x) ↔ isLimU hd hm x := by
  let spec := (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec
  by_cases hact : (x.1.1 (RWord.single c)).1 = true
  · have hact' : ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true := spec.toColorGraph.stays c x hact
    have hmark : ((spec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
      rw [spec.fullTurn_val_of_active c hact]
      simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
        show RWord.single c ≠ RWord.nil from fun h => by
          have := congrArg (fun u : RWord (Fin (d + 1)) => u.1.length) h; simp [RWord.single, RWord.nil] at this]
    rw [isLimU_iff_active_edge hd hm _ hact', isLimU_iff_active_edge hd hm x hact, hmark]
  · rw [spec.fullTurn_of_not_active c hact]

/-- `KMark.phase` is relatively locally constant on `KMark.limOrbit d` (finite discrete) AND on
`(KMark.limOrbit d)ᶜ` (every `KMark.pt n` is isolated)! -/
theorem kmark_phase_rel_clopen_lim (r : Fin d) :
    IsClosed {v : KMark d | v ∈ KMark.limOrbit d ∧ KMark.phase v = r} := by
  have hEq : {v : KMark d | v ∈ KMark.limOrbit d ∧ KMark.phase v = r} = {KMark.lim r} := by
    ext v; simp only [Set.mem_ofPred_eq, KMark.limOrbit, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, hph⟩; rw [show j = r from hph]
    · rintro rfl; exact ⟨⟨r, rfl⟩, rfl⟩
  rw [hEq]; exact isClosed_singleton

theorem kmark_phase_rel_open_pt (r : Fin d) :
    IsOpen {v : KMark d | v ∉ KMark.limOrbit d ∧ KMark.phase v = r} := by
  have hEq : {v : KMark d | v ∉ KMark.limOrbit d ∧ KMark.phase v = r} =
      ⋃ n ∈ {n : ℤ | KMark.phase (KMark.pt (d := d) n) = r}, ({KMark.pt (d := d) n} : Set (KMark d)) := by
    ext v; simp only [Set.mem_ofPred_eq, KMark.limOrbit, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    cases v with
    | pt n =>
      constructor
      · rintro ⟨_, hph⟩; exact ⟨n, hph, rfl⟩
      · rintro ⟨m, hph, hEq⟩; cases hEq; exact ⟨fun ⟨_, h⟩ => (by cases h), hph⟩
    | lim j =>
      constructor
      · rintro ⟨hno, _⟩; exact (hno ⟨j, rfl⟩).elim
      · rintro ⟨_, _, h⟩; cases h
  rw [hEq]
  exact isOpen_biUnion fun n _ => (KMark.isClopen_singleton_pt (d := d) n).isOpen

/-- On `U_lim` (closed) and `U_pt` (open), `borelPhaseLoadU` is relatively locally constant! -/
theorem borelPhaseLoadU_rel_lc_lim {i : Bool} (s : Bool) (k : ℕ) :
    IsLocallyConstant (fun x : {x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec // isLimU hd hm x} =>
      borelPhaseLoadU hd hm (a0 := aU0) (a1 := aU1) (g := g) (i := i) s k x.1) := by
  let spec := (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec
  apply locallyConstant_pi
  intro c
  -- `phaseLoadU x c = 1` iff `(x.1.1 (single c)).1 = true ∧ (x.1.1 (single c)).2.2.1.2 = KMark.lim 0` on `U_lim`!
  have hact_cont : Continuous (fun x : {x : FullTree spec // isLimU hd hm x} => (x.1.1.1 (RWord.single c)).1) :=
    continuous_fst.comp ((continuous_apply (RWord.single c)).comp
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)))
  have hkm_cont : Continuous (fun x : {x : FullTree spec // isLimU hd hm x} => (x.1.1.1 (RWord.single c)).2.2.1.2) :=
    continuous_snd.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
      ((continuous_apply (RWord.single c)).comp
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))))
  have hcl_ph : IsClopen {x : {x : FullTree spec // isLimU hd hm x} |
      (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} := by
    have hEq : {x : {x : FullTree spec // isLimU hd hm x} |
        (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} =
        {x | (x.1.1.1 (RWord.single c)).1 = true} ∩
          {x | (x.1.1.1 (RWord.single c)).2.2.1.2 ∈ KMark.limOrbit d ∧
            KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨ha, hph⟩ => ⟨ha, (isLimU_iff_active_edge hd hm x.1 ha).mp x.2, hph⟩, fun ⟨ha, _, hph⟩ => ⟨ha, hph⟩⟩
    have hcl_closed : IsClosed {x : {x : FullTree spec // isLimU hd hm x} |
        (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} := by
      rw [hEq]
      exact (isClosed_eq hact_cont continuous_const).inter ((kmark_phase_rel_clopen_lim 0).preimage hkm_cont)
    have hcompl_closed : IsClosed {x : {x : FullTree spec // isLimU hd hm x} |
        (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ := by
      have hC : {x : {x : FullTree spec // isLimU hd hm x} |
          (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ =
          {x | (x.1.1.1 (RWord.single c)).1 = false} ∪
          ⋃ (r : Fin d) (_ : r ≠ 0),
            ({x | (x.1.1.1 (RWord.single c)).1 = true} ∩
              {x | (x.1.1.1 (RWord.single c)).2.2.1.2 ∈ KMark.limOrbit d ∧
                KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = r}) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
        by_cases ha : (x.1.1.1 (RWord.single c)).1 = true
        · simp only [ha, true_and, Bool.true_eq_false, false_or]
          constructor
          · intro hne; exact ⟨_, hne, (isLimU_iff_active_edge hd hm x.1 ha).mp x.2, rfl⟩
          · rintro ⟨r, hne, _, hr⟩; rw [hr]; exact hne
        · have hf : (x.1.1.1 (RWord.single c)).1 = false := Bool.eq_false_iff.mpr ha
          simp [hf]
      rw [hC]
      exact (isClosed_eq hact_cont continuous_const).union
        (isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ =>
          (isClosed_eq hact_cont continuous_const).inter ((kmark_phase_rel_clopen_lim r).preimage hkm_cont))
    exact ⟨hcl_closed, hcompl_closed.isOpen_compl |> fun h => by simpa using h⟩
  have hph_lc : IsLocallyConstant (fun x : {x : FullTree spec // isLimU hd hm x} =>
      k * phaseLoadU hd hm x.1 c) := by
    convert (locallyConstant_if hcl_ph (.const 1) (.const 0)).comp (fun n => k * n) using 1
    funext x; simp only [Function.comp_apply, Function.const_apply, Set.mem_ofPred_eq, phaseLoadU]
    split_ifs <;> rfl
  have hnil_cont : Continuous (fun x : {x : FullTree spec // isLimU hd hm x} => x.1.1.1 RWord.nil) :=
    (continuous_apply RWord.nil).comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have hsing_cont : Continuous (fun x : {x : FullTree spec // isLimU hd hm x} => x.1.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have hmeta : IsLocallyConstant (fun x : {x : FullTree spec // isLimU hd hm x} =>
      ((x.1.1.1 RWord.nil).2.1, (x.1.1.1 (RWord.single c)).1, (x.1.1.1 (RWord.single c)).2.1)) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_fst.comp (continuous_snd.comp hnil_cont)).prodMk
        ((continuous_fst.comp hsing_cont).prodMk (continuous_fst.comp (continuous_snd.comp hsing_cont))))
  convert (hmeta.prodMk hph_lc).comp
    (fun p : (Fin (2 * m + 1) × Bool × Fin (2 * m + 1)) × ℕ =>
      if p.1.2.1 = true ∧ ¬ (p.1.1.1 = 2 * m ∧ levelSide i p.1.1 = s) ∧
        ¬ (p.1.2.2.1 = 2 * m ∧ levelSide i p.1.2.2 = s) then p.2 else 0) using 1
  funext x
  simp only [Function.comp_apply, borelPhaseLoadU, zeroTermLoad]

theorem borelPhaseLoadU_rel_lc_pt {i : Bool} (s : Bool) (k : ℕ) :
    IsLocallyConstant (fun x : {x : FullTree (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec // ¬ isLimU hd hm x} =>
      borelPhaseLoadU hd hm (a0 := aU0) (a1 := aU1) (g := g) (i := i) s k x.1) := by
  let spec := (partialBlockSpec d hd m hm aU0 aU1 g i).kTreeSpec
  apply locallyConstant_pi
  intro c
  have hact_cont : Continuous (fun x : {x : FullTree spec // ¬ isLimU hd hm x} => (x.1.1.1 (RWord.single c)).1) :=
    continuous_fst.comp ((continuous_apply (RWord.single c)).comp
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)))
  have hkm_cont : Continuous (fun x : {x : FullTree spec // ¬ isLimU hd hm x} => (x.1.1.1 (RWord.single c)).2.2.1.2) :=
    continuous_snd.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
      ((continuous_apply (RWord.single c)).comp
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))))
  have hcl_ph : IsClopen {x : {x : FullTree spec // ¬ isLimU hd hm x} |
      (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} := by
    have hEq : {x : {x : FullTree spec // ¬ isLimU hd hm x} |
        (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} =
        {x | (x.1.1.1 (RWord.single c)).1 = true} ∩
          {x | (x.1.1.1 (RWord.single c)).2.2.1.2 ∉ KMark.limOrbit d ∧
            KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨ha, hph⟩ => ⟨ha, fun hl => x.2 ((isLimU_iff_active_edge hd hm x.1 ha).mpr hl), hph⟩,
        fun ⟨ha, _, hph⟩ => ⟨ha, hph⟩⟩
    have hopen : IsOpen {x : {x : FullTree spec // ¬ isLimU hd hm x} |
        (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0} := by
      rw [hEq]
      exact ((isOpen_discrete ({true} : Set Bool)).preimage hact_cont).inter
        ((kmark_phase_rel_open_pt 0).preimage hkm_cont)
    have hcompl_open : IsOpen {x : {x : FullTree spec // ¬ isLimU hd hm x} |
        (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ := by
      have hC : {x : {x : FullTree spec // ¬ isLimU hd hm x} |
          (x.1.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ =
          {x | (x.1.1.1 (RWord.single c)).1 = false} ∪
          ⋃ (r : Fin d) (_ : r ≠ 0),
            ({x | (x.1.1.1 (RWord.single c)).1 = true} ∩
              {x | (x.1.1.1 (RWord.single c)).2.2.1.2 ∉ KMark.limOrbit d ∧
                KMark.phase (x.1.1.1 (RWord.single c)).2.2.1.2 = r}) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
        by_cases ha : (x.1.1.1 (RWord.single c)).1 = true
        · simp only [ha, true_and, Bool.true_eq_false, false_or]
          constructor
          · intro hne; exact ⟨_, hne, fun hl => x.2 ((isLimU_iff_active_edge hd hm x.1 ha).mpr hl), rfl⟩
          · rintro ⟨r, hne, _, hr⟩; rw [hr]; exact hne
        · have hf : (x.1.1.1 (RWord.single c)).1 = false := Bool.eq_false_iff.mpr ha
          simp [hf]
      rw [hC]
      exact ((isOpen_discrete ({false} : Set Bool)).preimage hact_cont).union
        (isOpen_iUnion fun r => isOpen_iUnion fun _ =>
          ((isOpen_discrete ({true} : Set Bool)).preimage hact_cont).inter
            ((kmark_phase_rel_open_pt r).preimage hkm_cont))
    exact ⟨isOpen_compl_iff.mp hcompl_open, hopen⟩
  have hph_lc : IsLocallyConstant (fun x : {x : FullTree spec // ¬ isLimU hd hm x} =>
      k * phaseLoadU hd hm x.1 c) := by
    convert (locallyConstant_if hcl_ph (.const 1) (.const 0)).comp (fun n => k * n) using 1
    funext x; simp only [Function.comp_apply, Function.const_apply, Set.mem_ofPred_eq, phaseLoadU]
    split_ifs <;> rfl
  have hnil_cont : Continuous (fun x : {x : FullTree spec // ¬ isLimU hd hm x} => x.1.1.1 RWord.nil) :=
    (continuous_apply RWord.nil).comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have hsing_cont : Continuous (fun x : {x : FullTree spec // ¬ isLimU hd hm x} => x.1.1.1 (RWord.single c)) :=
    (continuous_apply (RWord.single c)).comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have hmeta : IsLocallyConstant (fun x : {x : FullTree spec // ¬ isLimU hd hm x} =>
      ((x.1.1.1 RWord.nil).2.1, (x.1.1.1 (RWord.single c)).1, (x.1.1.1 (RWord.single c)).2.1)) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_fst.comp (continuous_snd.comp hnil_cont)).prodMk
        ((continuous_fst.comp hsing_cont).prodMk (continuous_fst.comp (continuous_snd.comp hsing_cont))))
  convert (hmeta.prodMk hph_lc).comp
    (fun p : (Fin (2 * m + 1) × Bool × Fin (2 * m + 1)) × ℕ =>
      if p.1.2.1 = true ∧ ¬ (p.1.1.1 = 2 * m ∧ levelSide i p.1.1 = s) ∧
        ¬ (p.1.2.2.1 = 2 * m ∧ levelSide i p.1.2.2 = s) then p.2 else 0) using 1
  funext x
  simp only [Function.comp_apply, borelPhaseLoadU, zeroTermLoad]

/-- Helper: if `S` is `IsFSigma` and `A ⊆ S` is relatively open in `S` (or relatively closed in `S`)
in a Cantor space, then `A` is `IsFSigma` in the ambient space! -/
theorem isFSigma_of_rel_open {X : Type*} [TopologicalSpace X] (hC : IsCantor X)
    {S : Set X} (hS : IsFSigma S) {A : Set S} (hA : IsOpen A) :
    IsFSigma (Subtype.val '' A) := by
  have : CompactSpace X := hC.compact
  have : TopologicalSpace.MetrizableSpace X := hC.metrizable
  have : SecondCountableTopology X := inferInstance
  rw [isOpen_induced_iff] at hA
  rcases hA with ⟨O, hO, rfl⟩
  have hEq : Subtype.val '' ((Subtype.val : S → X) ⁻¹' O) = S ∩ O := by
    ext x; simp
  rw [hEq]
  exact hS.inter (IsFSigma.of_isOpen hC.clopenBasis hO)

theorem isFSigma_of_rel_closed {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsFSigma S) {A : Set S} (hA : IsClosed A) :
    IsFSigma (Subtype.val '' A) := by
  rw [isClosed_induced_iff] at hA
  rcases hA with ⟨F, hF, rfl⟩
  have hEq : Subtype.val '' ((Subtype.val : S → X) ⁻¹' F) = S ∩ F := by
    ext x; simp
  rw [hEq]
  exact hS.inter (IsFSigma.of_isClosed hF)

/-- The three §8.3 old pieces `Old0` (clopen: `T₀ ∪ T₁`), `Old1` (closed: `U_lim`), `Old2`
(open: `U_pt`), plus `Aux` (clopen: `AuxRJ ⊕ (P ⊕ P)`). -/
def oldPiece (j : Fin 3) : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :=
  match j.1 with
  | 0 => Set.range (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun ∪
         Set.range (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun
  | 1 => (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' {x | isLimU hd hm x} ∪
         (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' {x | isLimU hd hm x}
  | _ => (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' {x | ¬ isLimU hd hm x} ∪
         (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' {x | ¬ isLimU hd hm x}

def auxSet : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :=
  Set.range (Sum.inr : AuxRJ hd hm aT0 aT1 aU0 aU1 g ⊕ (AF.P ⊕ AF.P) → AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P)

theorem isClopen_auxSet : IsClopen (auxSet hd hm AF) :=
  ⟨IsClosedEmbedding.isClosed_range .inr, IsOpenEmbedding.isOpen_range .inr⟩

theorem isClopen_oldPiece0 : IsClopen (oldPiece hd hm AF ⟨0, by omega⟩) :=
  (embT0 ..).rangeClopen.2.union (embT1 ..).rangeClopen.2

theorem isClosed_oldPiece1 : IsClosed (oldPiece hd hm AF ⟨1, by omega⟩) :=
  ((embU0 ..).closedMap _ (isClosed_isLimU hd hm false)).union
    ((embU1 ..).closedMap _ (isClosed_isLimU hd hm true))

theorem isOpen_oldPiece2 : IsOpen (oldPiece hd hm AF ⟨2, by omega⟩) :=
  ((embU0 ..).openMap _ (isClosed_isLimU hd hm false).isOpen_compl).union
    ((embU1 ..).openMap _ (isClosed_isLimU hd hm true).isOpen_compl)

theorem isFSigma_oldPiece (j : Fin 3) : IsFSigma (oldPiece hd hm AF j) := by
  have : CompactSpace (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) := AF.hCantor.compact
  have : TopologicalSpace.MetrizableSpace (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) := AF.hCantor.metrizable
  have : SecondCountableTopology (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) := inferInstance
  fin_cases j
  · exact IsFSigma.of_isClosed (isClopen_oldPiece0 hd hm AF).isClosed
  · exact IsFSigma.of_isClosed (isClosed_oldPiece1 hd hm AF)
  · exact IsFSigma.of_isOpen AF.hCantor.clopenBasis (isOpen_oldPiece2 hd hm AF)

theorem mem_oldPiece_or_aux (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) :
    (∃ j : Fin 3, x ∈ oldPiece hd hm AF j) ∨ x ∈ auxSet hd hm AF := by
  rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
  · left; exact ⟨⟨0, by omega⟩, by simp only [oldPiece]; exact Or.inl ⟨xT0, rfl⟩⟩
  · left; exact ⟨⟨0, by omega⟩, by simp only [oldPiece]; exact Or.inr ⟨xT1, rfl⟩⟩
  · left; by_cases h : isLimU hd hm xU0
    · exact ⟨⟨1, by omega⟩, by simp only [oldPiece]; exact Or.inl ⟨xU0, h, rfl⟩⟩
    · exact ⟨⟨2, by omega⟩, by simp only [oldPiece]; exact Or.inl ⟨xU0, h, rfl⟩⟩
  · left; by_cases h : isLimU hd hm xU1
    · exact ⟨⟨1, by omega⟩, by simp only [oldPiece]; exact Or.inr ⟨xU1, h, rfl⟩⟩
    · exact ⟨⟨2, by omega⟩, by simp only [oldPiece]; exact Or.inr ⟨xU1, h, rfl⟩⟩
  · right; exact ⟨aux, rfl⟩

/-- The canonical §8.1 Borel load `ℓ_s` on `AF.G` for `k ∈ T_s` (using clopen loads on `T`-spaces
and `borelPhaseLoadU` on `U`-spaces) is relatively locally constant on `oldPiece j` (`j : Fin 3`)
and on `auxSet`! -/
theorem phaseCombinedLoad_rel_lc (s : Bool) (k : ℕ)
    {ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    (hT0lc : IsLocallyConstant ℓT0) (hT1lc : IsLocallyConstant ℓT1) :
    let ℓ : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
      fun x c => combineOldLoads hd hm AF ℓT0 ℓT1
        (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k) x c +
        (if s = false then auxLoad0 hd hm AF k x c else auxLoad1 hd hm AF k x c)
    (∀ j : Fin 3, IsLocallyConstant (fun x : oldPiece hd hm AF j => ℓ x.1)) ∧
    IsLocallyConstant (fun x : auxSet hd hm AF => ℓ x.1) := by
  intro ℓ
  have haux_lc : IsLocallyConstant (fun x => if s = false then auxLoad0 hd hm AF k x else auxLoad1 hd hm AF k x) := by
    cases s; exact auxLoad0_lc hd hm AF k; exact auxLoad1_lc hd hm AF k
  have hT_lc : IsLocallyConstant (fun x c =>
      embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0 x c +
      embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1 x c) :=
    locallyConstant_add_load (embedOldLoad_lc _ hT0lc) (embedOldLoad_lc _ hT1lc)
  have hsuff' : ∀ (S : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P)),
      IsLocallyConstant (fun x : S => fun c =>
        embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c +
        embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c) →
      IsLocallyConstant (fun x : S => ℓ x.1) := fun S hU => by
    have h1 : IsLocallyConstant (fun x : S =>
        (embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0 x.1,
         embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1 x.1,
         (fun c => embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c +
           embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c),
         (if s = false then auxLoad0 hd hm AF k x.1 else auxLoad1 hd hm AF k x.1))) :=
      ((embedOldLoad_lc _ hT0lc).comp_continuous continuous_subtypeVal).prodMk
        (((embedOldLoad_lc _ hT1lc).comp_continuous continuous_subtypeVal).prodMk
          (hU.prodMk (haux_lc.comp_continuous continuous_subtypeVal)))
    have hEq : (fun x : S => ℓ x.1) =
        (fun p : (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) × (Fin (d + 1) → ℕ) =>
          fun c => p.1 c + p.2.1 c + p.2.2.1 c + p.2.2.2 c) ∘
        (fun x : S =>
          (embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0 x.1,
           embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1 x.1,
           (fun c => embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c +
             embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c),
           (if s = false then auxLoad0 hd hm AF k x.1 else auxLoad1 hd hm AF k x.1))) := by
      funext x c
      change combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k) x.1 c +
        (if s = false then auxLoad0 hd hm AF k x.1 c else auxLoad1 hd hm AF k x.1 c) = _
      cases s with
      | false => simp only [combineOldLoads, Function.comp_apply, ↓reduceIte]; omega
      | true => simp only [combineOldLoads, Function.comp_apply, Bool.true_eq_false, ↓reduceIte]; omega
    rw [hEq]; exact h1.comp _
  refine ⟨fun j => hsuff' _ ?_, hsuff' _ ?_⟩
  · fin_cases j
    · -- On `oldPiece 0` (`T₀ ∪ T₁`), both `U₀` and `U₁` loads are identically `0`!
      have h0 : (fun x : oldPiece hd hm AF ⟨0, by omega⟩ => fun c =>
          embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c +
          embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c) =
          fun _ _ => 0 := by
        funext ⟨x, hx⟩ c
        simp only [oldPiece] at hx
        rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · rw [embedOldLoad_apply_notMem (embU0 ..) _ (x := (embT0 ..).toFun a) (fun _ h => by cases h),
              embedOldLoad_apply_notMem (embU1 ..) _ (x := (embT0 ..).toFun a) (fun _ h => by cases h)]
        · rw [embedOldLoad_apply_notMem (embU0 ..) _ (x := (embT1 ..).toFun a) (fun _ h => by cases h),
              embedOldLoad_apply_notMem (embU1 ..) _ (x := (embT1 ..).toFun a) (fun _ h => by cases h)]
      rw [h0]; exact .const _
    · -- On `oldPiece 1` (`U₀_lim ∪ U₁_lim`), use `borelPhaseLoadU_rel_lc_lim`!
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨x, hx⟩
      have hx' := hx; simp only [oldPiece] at hx'
      rcases hx' with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · have hev := (IsLocallyConstant.iff_eventually_eq _).mp (borelPhaseLoadU_rel_lc_lim hd hm (aU0 := aU0) (aU1 := aU1) (g := g) (i := false) s k) ⟨a, ha⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
        obtain ⟨W, hWsub, hWopen, haW⟩ := mem_nhds_iff.mp hev
        have hopen : IsOpen ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W) := (embU0 ..).openMap W hWopen
        have hnhds : (Subtype.val ⁻¹' ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W)) ∈
            nhds (⟨(embU0 ..).toFun a, hx⟩ : oldPiece hd hm AF ⟨1, by omega⟩) :=
          (hopen.preimage continuous_subtypeVal).mem_nhds ⟨a, haW, rfl⟩
        filter_upwards [hnhds] with ⟨y, hy⟩ ⟨b, hbW, hbEq⟩
        subst hbEq
        have hbLim : isLimU hd hm b := by
          simp only [oldPiece] at hy
          rcases hy with ⟨b', hb', hEq⟩ | ⟨_, _, hEq⟩
          · exact (embU0 ..).inj hEq ▸ hb'
          · cases hEq
        funext c
        rw [embedOldLoad_apply_mem, embedOldLoad_apply_mem,
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h),
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)]
        exact congrArg (fun f => f c + 0) (hWsub hbW ⟨b, hbLim⟩ rfl)
      · have hev := (IsLocallyConstant.iff_eventually_eq _).mp (borelPhaseLoadU_rel_lc_lim hd hm (aU0 := aU0) (aU1 := aU1) (g := g) (i := true) s k) ⟨a, ha⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
        obtain ⟨W, hWsub, hWopen, haW⟩ := mem_nhds_iff.mp hev
        have hopen : IsOpen ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W) := (embU1 ..).openMap W hWopen
        have hnhds : (Subtype.val ⁻¹' ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W)) ∈
            nhds (⟨(embU1 ..).toFun a, hx⟩ : oldPiece hd hm AF ⟨1, by omega⟩) :=
          (hopen.preimage continuous_subtypeVal).mem_nhds ⟨a, haW, rfl⟩
        filter_upwards [hnhds] with ⟨y, hy⟩ ⟨b, hbW, hbEq⟩
        subst hbEq
        have hbLim : isLimU hd hm b := by
          simp only [oldPiece] at hy
          rcases hy with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
          · cases hEq
          · exact (embU1 ..).inj hEq ▸ hb'
        funext c
        rw [embedOldLoad_apply_mem, embedOldLoad_apply_mem,
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h),
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)]
        exact congrArg (fun f => 0 + f c) (hWsub hbW ⟨b, hbLim⟩ rfl)
    · -- On `oldPiece 2` (`U₀_pt ∪ U₁_pt`), use `borelPhaseLoadU_rel_lc_pt`!
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨x, hx⟩
      have hx' := hx; simp only [oldPiece] at hx'
      rcases hx' with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · have hev := (IsLocallyConstant.iff_eventually_eq _).mp (borelPhaseLoadU_rel_lc_pt hd hm (aU0 := aU0) (aU1 := aU1) (g := g) (i := false) s k) ⟨a, ha⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
        obtain ⟨W, hWsub, hWopen, haW⟩ := mem_nhds_iff.mp hev
        have hopen : IsOpen ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W) := (embU0 ..).openMap W hWopen
        have hnhds : (Subtype.val ⁻¹' ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W)) ∈
            nhds (⟨(embU0 ..).toFun a, hx⟩ : oldPiece hd hm AF ⟨2, by omega⟩) :=
          (hopen.preimage continuous_subtypeVal).mem_nhds ⟨a, haW, rfl⟩
        filter_upwards [hnhds] with ⟨y, hy⟩ ⟨b, hbW, hbEq⟩
        subst hbEq
        have hbPt : ¬ isLimU hd hm b := by
          simp only [oldPiece] at hy
          rcases hy with ⟨b', hb', hEq⟩ | ⟨_, _, hEq⟩
          · exact (embU0 ..).inj hEq ▸ hb'
          · cases hEq
        funext c
        rw [embedOldLoad_apply_mem, embedOldLoad_apply_mem,
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h),
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)]
        exact congrArg (fun f => f c + 0) (hWsub hbW ⟨b, hbPt⟩ rfl)
      · have hev := (IsLocallyConstant.iff_eventually_eq _).mp (borelPhaseLoadU_rel_lc_pt hd hm (aU0 := aU0) (aU1 := aU1) (g := g) (i := true) s k) ⟨a, ha⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
        obtain ⟨W, hWsub, hWopen, haW⟩ := mem_nhds_iff.mp hev
        have hopen : IsOpen ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W) := (embU1 ..).openMap W hWopen
        have hnhds : (Subtype.val ⁻¹' ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun '' W)) ∈
            nhds (⟨(embU1 ..).toFun a, hx⟩ : oldPiece hd hm AF ⟨2, by omega⟩) :=
          (hopen.preimage continuous_subtypeVal).mem_nhds ⟨a, haW, rfl⟩
        filter_upwards [hnhds] with ⟨y, hy⟩ ⟨b, hbW, hbEq⟩
        subst hbEq
        have hbPt : ¬ isLimU hd hm b := by
          simp only [oldPiece] at hy
          rcases hy with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
          · cases hEq
          · exact (embU1 ..).inj hEq ▸ hb'
        funext c
        rw [embedOldLoad_apply_mem, embedOldLoad_apply_mem,
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h),
          embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)]
        exact congrArg (fun f => 0 + f c) (hWsub hbW ⟨b, hbPt⟩ rfl)
  · -- On `auxSet`, both `U₀` and `U₁` loads are identically `0`!
    have h0 : (fun x : auxSet hd hm AF => fun c =>
        embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c +
        embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) (borelPhaseLoadU hd hm s k) x.1 c) =
        fun _ _ => 0 := by
      funext ⟨x, hx⟩ c
      rcases hx with ⟨aux, rfl⟩
      rw [embedOldLoad_apply_notMem (embU0 ..) _ (x := Sum.inr aux) (fun _ h => by cases h),
          embedOldLoad_apply_notMem (embU1 ..) _ (x := Sum.inr aux) (fun _ h => by cases h)]
    rw [h0]; exact .const _


end BaireOneAttainment
end ConcreteParams
end SpectraVerification
end Theorem1
end Paper3
