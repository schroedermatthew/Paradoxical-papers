import Paper3.Thm1BairePieces

/-!
# Paper 3, §8.3: Relative local constancy of the induced one-sided instruction (`phaseCombinedInst_rel_lc`)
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

section BaireOneAttainment

/-- **§8.3**: The instructions made from the load `ℓ_s` of §8.1 are locally constant on each
`oldPiece j` and on `auxSet`. At `x` they use the loads at a neighbor only along edges of positive
load. -/
theorem phaseCombinedInst_rel_lc (s : Bool) (k : ℕ)
    {ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    (hT0v : (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.ValidLoad ℓT0)
    (hT1v : (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.ValidLoad ℓT1)
    (hT0lc : IsLocallyConstant ℓT0) (hT1lc : IsLocallyConstant ℓT1)
    (hT0_tm : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m → ∀ c, ℓT0 x c = 0)
    (hT1_tm : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m → ∀ c, ℓT1 x c = 0) :
    let ℓ : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P → Fin (d + 1) → ℕ :=
      fun x c => combineOldLoads hd hm AF ℓT0 ℓT1
        (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k) x c +
        (if s = false then auxLoad0 hd hm AF k x c else auxLoad1 hd hm AF k x c)
    let inst := AF.G.instOfLoad k ℓ
    (∀ j : Fin 3, IsLocallyConstant (fun x : oldPiece hd hm AF j => inst x.1)) ∧
    IsLocallyConstant (fun x : auxSet hd hm AF => inst x.1) := by
  intro ℓ inst
  obtain ⟨hℓ_old, hℓ_aux⟩ := phaseCombinedLoad_rel_lc hd hm AF s k hT0lc hT1lc
  -- The instruction at `x` uses the loads `ℓ (AF.G.turn c x)` at a neighbor only if `0 < ℓ x c`.
  -- So the loads at all other neighbors may be replaced by `0` (`maskedNb` below). This is needed
  -- at the auxiliary vertices next to a terminal, since the loads at a terminal can depend on the
  -- phase. If the edge to the terminal has positive load, then this load is `k` and all other
  -- edges at the terminal have load `0` (`hℓ_theta0` and `hℓ_theta1`).
  have hblock_ext : ∀ (u : Fin (d + 1) → ℕ) (nb₁ nb₂ : Fin (d + 1) → Fin (d + 1) → ℕ),
      (∀ c, 0 < u c → nb₁ c = nb₂ c) → ColorGraph.blockInstAt k u nb₁ = ColorGraph.blockInstAt k u nb₂ := by
    intro u nb₁ nb₂ hnb
    funext r
    unfold ColorGraph.blockInstAt
    dsimp only
    by_cases hex : ∃ j : Fin (Fintype.card (Fin (d + 1))),
        prefixSum (fun a => u ((Fintype.equivFin (Fin (d + 1))).symm a)) j ≤ r.val ∧
        r.val < prefixSum (fun a => u ((Fintype.equivFin (Fin (d + 1))).symm a)) j +
          u ((Fintype.equivFin (Fin (d + 1))).symm j)
    · simp only [hex, ↓reduceDIte]
      have ⟨h1, h2⟩ := Classical.choose_spec hex
      have hpos : 0 < u ((Fintype.equivFin (Fin (d + 1))).symm (Classical.choose hex)) := by omega
      rw [hnb _ hpos]
    · simp only [hex, ↓reduceDIte]
  -- The loads at the neighbors, with `0` for each neighbor along an edge of load `0`.
  let maskedNb (x : AssembledV hd hm aT0 aT1 aU0 aU1 g AF.P) (c : Fin (d + 1)) : Fin (d + 1) → ℕ :=
    if 0 < ℓ x c then ℓ (AF.G.turn c x) else fun _ => 0
  have hinst_eq : ∀ x, inst x = ColorGraph.blockInstAt k (ℓ x) (maskedNb x) := fun x =>
    hblock_ext (ℓ x) (fun c => ℓ (AF.G.turn c x)) (maskedNb x) (fun c hc => by simp [maskedNb, hc])
  -- Helper: if `0 < ℓ x c` then `x ∈ AF.G.active c`!
  have hℓ_valid : AF.G.ValidLoad ℓ :=
    validLoad_add (combineOldLoads_valid hd hm AF hT0v hT1v (borelPhaseLoadU_valid hd hm s k) (borelPhaseLoadU_valid hd hm s k))
      (by cases s; exact auxLoad0_valid hd hm AF k; exact auxLoad1_valid hd hm AF k)
  -- Helper: `ℓ (embOld0 t)` when `s = false` and `ℓ (embOld1 t)` when `s = true` are locally constant on `Theta0`/`Theta1`!
  have hℓ_theta0 : s = false → ∀ (t : Theta0 hd hm aT0 aT1 aU0 aU1 g) (c : Fin (d + 1)),
      ℓ ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) c =
        if theta0Color hd hm aT0 aT1 aU0 aU1 g t = c then k else 0 := by
    intro hs t c
    have hOld0 : combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k)
        ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) c = 0 := by
      rcases t with ⟨xT, hxT⟩ | ⟨xU, hxU⟩
      · have hs0 : levelSide false (xT.1.1 RWord.nil).2.1 = false := by
          have : (xT.1.1 RWord.nil).2.1.1 = 2 * m := hxT; simp [levelSide, this]
        change combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k)
            ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT) c = 0
        dsimp only [combineOldLoads]
        rw [embedOldLoad_apply_mem (embT0 ..),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
        simp only [add_zero]
        exact hT0_tm xT (hs0.trans hs.symm) hxT c
      · have hs0 : levelSide false (xU.1.1 RWord.nil).2.1 = false := by
          have : (xU.1.1 RWord.nil).2.1.1 = 2 * m := hxU; simp [levelSide, this]
        change combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k)
            ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU) c = 0
        dsimp only [combineOldLoads]
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embU0 ..),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
        simp only [zero_add, add_zero]
        exact (borelPhaseLoadU_props hd hm (a0 := aU0) (a1 := aU1) (g := g) (i := false) s k).2.1 xU
          (hs0.trans hs.symm) hxU c
    have hAlp0 : ∀ p : ColClass d hd × GBox g,
        alphaCellLoad hd hm AF p.1 p.2 k ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) c = 0 := fun p => by
      apply Nat.eq_zero_of_le_zero
      calc alphaCellLoad hd hm AF p.1 p.2 k ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) c
          ≤ ∑ i : Fin (d + 1), alphaCellLoad hd hm AF p.1 p.2 k ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        _ = 0 := by
            by_cases hz : p.2 = visBoxZero g
            · unfold alphaCellLoad; exact sum_matchingLoad_of_notMem _ _ _ _
                (by simp only [hz, ↓reduceIte]; rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> rcases t with _ | _ <;> cases h)
                (by rintro ⟨_, _, h⟩; rcases t with _ | _ <;> cases h)
            · unfold alphaCellLoad; exact sum_matchingLoad_of_notMem _ _ _ _
                (by simp only [hz, ↓reduceIte]; rintro ⟨_, _, h⟩; rcases t with _ | _ <;> cases h)
                (by rintro ⟨_, _, h⟩; rcases t with _ | _ <;> cases h)
    have hQ0 : qIdLoad hd hm AF k ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) c = 0 := by
      unfold qIdLoad matchingLoad
      split_ifs with h1 _ h2 _
      · exfalso; rcases h1 with ⟨_, h⟩; rcases t with _ | _ <;> cases h
      · rfl
      · exfalso; rcases h2 with ⟨_, h⟩; rcases t with _ | _ <;> cases h
      · rfl
      · rfl
    have hT0eq : term0Load hd hm AF (fun _ => k) ((embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun t) c =
        if theta0Color hd hm aT0 aT1 aU0 aU1 g t = c then k else 0 := by
      have hmem : (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t ∈
          Set.range (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun := ⟨t, rfl⟩
      have hinv : (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.symm
          ⟨(embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t, hmem⟩ = t := by
        apply (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.injective
        rw [(embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.apply_symm_apply]; rfl
      unfold term0Load matchingLoad
      dsimp only
      simp only [hmem, ↓reduceDIte, hinv]
    dsimp only [ℓ]
    rw [hOld0, zero_add]
    simp only [hs, ↓reduceIte, auxLoad0, hT0eq, hAlp0, Finset.sum_const_zero, hQ0, add_zero]
  have hℓ_theta1 : s = true → ∀ (t : Theta1 hd hm aT0 aT1 aU0 aU1 g) (c : Fin (d + 1)),
      ℓ ((embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun t) c =
        if theta1Color hd hm aT0 aT1 aU0 aU1 g t = c then k else 0 := by
    intro hs t c
    have hOld1 : combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k)
        ((embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun t) c = 0 := by
      rcases t with ⟨xT, hxT⟩ | ⟨xU, hxU⟩
      · have hs1 : levelSide true (xT.1.1 RWord.nil).2.1 = true := by
          have : (xT.1.1 RWord.nil).2.1.1 = 2 * m := hxT; simp [levelSide, this]
        change combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k)
            ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT) c = 0
        dsimp only [combineOldLoads]
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embT1 ..),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
        simp only [zero_add, add_zero]
        exact hT1_tm xT (hs1.trans hs.symm) hxT c
      · have hs1 : levelSide true (xU.1.1 RWord.nil).2.1 = true := by
          have : (xU.1.1 RWord.nil).2.1.1 = 2 * m := hxU; simp [levelSide, this]
        change combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k)
            ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU) c = 0
        dsimp only [combineOldLoads]
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embU1 ..)]
        simp only [zero_add]
        exact (borelPhaseLoadU_props hd hm (a0 := aU0) (a1 := aU1) (g := g) (i := true) s k).2.1 xU
          (hs1.trans hs.symm) hxU c
    have hB0 : betaLoad hd hm AF k ((embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun t) c = 0 := by
      unfold betaLoad matchingLoad
      split_ifs with h1 _ h2 _
      · exfalso; rcases h1 with ⟨_, h⟩; rcases t with _ | _ <;> cases h
      · rfl
      · exfalso; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases t with _ | _ <;> cases h
      · rfl
      · rfl
    have hG0 : gammaLoad hd hm AF k ((embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun t) c = 0 := by
      unfold gammaLoad matchingLoad
      split_ifs with h1 _ h2 _
      · exfalso; rcases h1 with ⟨_, h⟩; rcases t with _ | _ <;> cases h
      · rfl
      · exfalso; rcases h2 with ⟨_, h⟩; rcases t with _ | _ <;> cases h
      · rfl
      · rfl
    have hT1eq : term1Load hd hm AF (fun _ => k) ((embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun t) c =
        if theta1Color hd hm aT0 aT1 aU0 aU1 g t = c then k else 0 := by
      have hnot : (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t ∉
          Set.range (embR0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun := by
        rintro ⟨_, h⟩; rcases t with _ | _ <;> cases h
      have hmem : (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t ∈
          Set.range (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun := ⟨t, rfl⟩
      have hinv : (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.symm
          ⟨(embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun t, hmem⟩ = t := by
        apply (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.injective
        rw [(embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).homeoRange.apply_symm_apply]; rfl
      unfold term1Load matchingLoad
      dsimp only
      simp only [hnot, hmem, ↓reduceDIte, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
        Homeomorph.symm_apply_apply, hinv]
    dsimp only [ℓ]
    rw [hOld1, zero_add]
    simp only [hs, Bool.true_eq_false, ↓reduceIte, auxLoad1, hT1eq, hB0, hG0, add_zero]
  -- Now prove `maskedNb` is locally constant on each `oldPiece j` and on `auxSet`!
  have hnb_old : ∀ j : Fin 3, IsLocallyConstant (fun x : oldPiece hd hm AF j => maskedNb x.1) := by
    intro j
    apply locallyConstant_pi
    intro c
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hev_ℓ := (IsLocallyConstant.iff_eventually_eq _).mp (hℓ_old j) x
    by_cases hpos : 0 < ℓ x.1 c
    · have hact : x.1 ∈ AF.G.active c := by
        by_contra hn; have := hℓ_valid.off x.1 c hn; omega
      by_cases htoAux : AF.G.turn c x.1 ∈ auxSet hd hm AF
      · -- `AF.G.turn c` maps a neighborhood of `x` into `auxSet` (clopen!), where `ℓ` is locally constant!
        have hev_aux := (IsLocallyConstant.iff_eventually_eq _).mp hℓ_aux ⟨AF.G.turn c x.1, htoAux⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev_aux
        have hcont : Continuous (fun y : oldPiece hd hm AF j => AF.G.turn c y.1) :=
          (AF.G.turn c).continuous.comp continuous_subtypeVal
        filter_upwards [hev_ℓ, hcont.continuousAt.preimage_mem_nhds ((isClopen_auxSet hd hm AF).isOpen.mem_nhds htoAux),
          hcont.continuousAt.preimage_mem_nhds hev_aux] with y hyℓ hyAux hyVal
        have hpos_y : 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
        simp only [maskedNb, hpos, hpos_y, ↓reduceIte]
        exact hyVal ⟨AF.G.turn c y.1, hyAux⟩ rfl
      · -- `AF.G.turn c x.1` is NOT in `auxSet`, so `x.1` takes an OLD edge! Hence `AF.G.turn c` stays in `oldPiece j`!
        have hsame : ∀ y : oldPiece hd hm AF j, y.1 ∈ AF.G.active c → AF.G.turn c y.1 ∉ auxSet hd hm AF →
            AF.G.turn c y.1 ∈ oldPiece hd hm AF j := by
          intro y hyAct hyNotAux
          rcases y with ⟨y, hy⟩
          fin_cases j
          · rcases hy with ⟨a, rfl⟩ | ⟨a, rfl⟩
            · rcases (AF.oldT0_active a c).mp hyAct with ha | ⟨htm, rfl⟩
              · rw [AF.oldT0_turn_old a c ha]; exact Or.inl ⟨_, rfl⟩
              · exfalso; apply hyNotAux
                have h1 := (AF.term0_edge (Sum.inl ⟨a, htm⟩)).2
                change AF.G.turn _ ((embT0 ..).toFun a) = _ at h1
                rw [h1]; exact ⟨_, rfl⟩
            · rcases (AF.oldT1_active a c).mp hyAct with ha | ⟨htm, rfl⟩
              · rw [AF.oldT1_turn_old a c ha]; exact Or.inr ⟨_, rfl⟩
              · exfalso; apply hyNotAux
                have h1 := (AF.term1_edge (Sum.inl ⟨a, htm⟩)).2
                have h2 := congrArg (AF.G.turn (theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨a, htm⟩))) h1
                rw [AF.G.invol] at h2
                change _ = AF.G.turn _ ((embT1 ..).toFun a) at h2
                rw [← h2]; exact ⟨_, rfl⟩
          · rcases hy with ⟨a, haLim, rfl⟩ | ⟨a, haLim, rfl⟩
            · rcases (AF.oldU0_active a c).mp hyAct with ha | ⟨htm, rfl⟩
              · rw [AF.oldU0_turn_old a c ha]
                exact Or.inl ⟨_, (isLimU_fullTurn_iff hd hm c a).mpr haLim, rfl⟩
              · exfalso; apply hyNotAux
                have h1 := (AF.term0_edge (Sum.inr ⟨a, htm⟩)).2
                change AF.G.turn _ ((embU0 ..).toFun a) = _ at h1
                rw [h1]; exact ⟨_, rfl⟩
            · rcases (AF.oldU1_active a c).mp hyAct with ha | ⟨htm, rfl⟩
              · rw [AF.oldU1_turn_old a c ha]
                exact Or.inr ⟨_, (isLimU_fullTurn_iff hd hm c a).mpr haLim, rfl⟩
              · exfalso; apply hyNotAux
                have h1 := (AF.term1_edge (Sum.inr ⟨a, htm⟩)).2
                have h2 := congrArg (AF.G.turn (theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨a, htm⟩))) h1
                rw [AF.G.invol] at h2
                change _ = AF.G.turn _ ((embU1 ..).toFun a) at h2
                rw [← h2]; exact ⟨_, rfl⟩
          · rcases hy with ⟨a, haPt, rfl⟩ | ⟨a, haPt, rfl⟩
            · rcases (AF.oldU0_active a c).mp hyAct with ha | ⟨htm, rfl⟩
              · rw [AF.oldU0_turn_old a c ha]
                exact Or.inl ⟨_, fun hl => haPt ((isLimU_fullTurn_iff hd hm c a).mp hl), rfl⟩
              · exfalso; apply hyNotAux
                have h1 := (AF.term0_edge (Sum.inr ⟨a, htm⟩)).2
                change AF.G.turn _ ((embU0 ..).toFun a) = _ at h1
                rw [h1]; exact ⟨_, rfl⟩
            · rcases (AF.oldU1_active a c).mp hyAct with ha | ⟨htm, rfl⟩
              · rw [AF.oldU1_turn_old a c ha]
                exact Or.inr ⟨_, fun hl => haPt ((isLimU_fullTurn_iff hd hm c a).mp hl), rfl⟩
              · exfalso; apply hyNotAux
                have h1 := (AF.term1_edge (Sum.inr ⟨a, htm⟩)).2
                have h2 := congrArg (AF.G.turn (theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨a, htm⟩))) h1
                rw [AF.G.invol] at h2
                change _ = AF.G.turn _ ((embU1 ..).toFun a) at h2
                rw [← h2]; exact ⟨_, rfl⟩
        have htx_in : AF.G.turn c x.1 ∈ oldPiece hd hm AF j := hsame x hact htoAux
        have hev_old := (IsLocallyConstant.iff_eventually_eq _).mp (hℓ_old j) ⟨AF.G.turn c x.1, htx_in⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev_old
        have hcont : Continuous (fun y : oldPiece hd hm AF j => AF.G.turn c y.1) :=
          (AF.G.turn c).continuous.comp continuous_subtypeVal
        filter_upwards [hev_ℓ,
          (AF.G.active_clopen c).isOpen.preimage continuous_subtypeVal |>.mem_nhds hact,
          hcont.continuousAt.preimage_mem_nhds ((isClopen_auxSet hd hm AF).isClosed.isOpen_compl.mem_nhds htoAux),
          hcont.continuousAt.preimage_mem_nhds hev_old] with y hyℓ hyAct hyNotAux hyVal
        have hpos_y : 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
        simp only [maskedNb, hpos, hpos_y, ↓reduceIte]
        exact hyVal ⟨AF.G.turn c y.1, hsame y hyAct hyNotAux⟩ rfl
    · filter_upwards [hev_ℓ] with y hyℓ
      have hnot_y : ¬ 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
      simp [maskedNb, hpos, hnot_y]
  have hnb_aux : IsLocallyConstant (fun x : auxSet hd hm AF => maskedNb x.1) := by
    apply locallyConstant_pi
    intro c
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hev_ℓ := (IsLocallyConstant.iff_eventually_eq _).mp hℓ_aux x
    by_cases hpos : 0 < ℓ x.1 c
    · by_cases htoAux : AF.G.turn c x.1 ∈ auxSet hd hm AF
      · have hev_aux := (IsLocallyConstant.iff_eventually_eq _).mp hℓ_aux ⟨AF.G.turn c x.1, htoAux⟩
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev_aux
        have hcont : Continuous (fun y : auxSet hd hm AF => AF.G.turn c y.1) :=
          (AF.G.turn c).continuous.comp continuous_subtypeVal
        filter_upwards [hev_ℓ,
          hcont.continuousAt.preimage_mem_nhds ((isClopen_auxSet hd hm AF).isOpen.mem_nhds htoAux),
          hcont.continuousAt.preimage_mem_nhds hev_aux] with y hyℓ hyAux hyVal
        have hpos_y : 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
        simp only [maskedNb, hpos, hpos_y, ↓reduceIte]
        exact hyVal ⟨AF.G.turn c y.1, hyAux⟩ rfl
      · -- `x ∈ auxSet`, `0 < ℓ x c`, and `AF.G.turn c x ∉ auxSet`!
        -- So `s = false` with `x ∈ R₁` and `AF.G.turn c x ∈ embOld0`, OR `s = true` with `x ∈ R₀` and `AF.G.turn c x ∈ embOld1`!
        -- In BOTH cases, `ℓ` on `embOld0` / `embOld1` is locally constant (depends ONLY on `theta0Color`/`theta1Color`!)!
        cases hs : s with
        | false =>
          have hmemOld0 : AF.G.turn c x.1 ∈ Set.range (embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun := by
            -- Since `x ∈ auxSet`, `combineOldLoads x c = 0`, `alpha` maps `Aux ↔ Aux`, `qId` maps `Aux ↔ Aux`.
            -- Hence `0 < ℓ x c` with `AF.G.turn c x ∉ auxSet` forces `0 < term0Load ... x c`, so `x ∈ R₁` and `AF.G.turn c x ∈ embOld0`!
            have hact : x.1 ∈ AF.G.active c := by by_contra hn; have := hℓ_valid.off x.1 c hn; omega
            have hterm_pos : 0 < term0Load hd hm AF (fun _ => k) x.1 c := by
              by_contra h0; push Not at h0; have h0' : term0Load hd hm AF (fun _ => k) x.1 c = 0 := Nat.eq_zero_of_le_zero h0
              have hold0 : combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm false k) (borelPhaseLoadU hd hm false k) x.1 c = 0 := by
                rcases x.2 with ⟨aux, hEq⟩
                rw [← hEq]; dsimp only [combineOldLoads]
                rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
                    embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
                    embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
                    embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
              have halp0 : (∑ p : ColClass d hd × GBox g, alphaCellLoad hd hm AF p.1 p.2 k x.1 c) = 0 := by
                refine Finset.sum_eq_zero fun p _ => ?_
                have hv := alphaCellLoad_valid hd hm AF p.1 p.2 k
                rw [← hv.symm x.1 c hact]
                apply Nat.eq_zero_of_le_zero
                calc alphaCellLoad hd hm AF p.1 p.2 k (AF.G.turn c x.1) c
                    ≤ ∑ i : Fin (d + 1), alphaCellLoad hd hm AF p.1 p.2 k (AF.G.turn c x.1) i :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
                  _ = 0 := by
                      by_cases hz : p.2 = visBoxZero g
                      · unfold alphaCellLoad; exact sum_matchingLoad_of_notMem _ _ _ _
                          (by simp only [hz, ↓reduceIte]; rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> apply htoAux <;> rw [← h] <;> exact ⟨_, rfl⟩)
                          (by rintro ⟨_, _, h⟩; apply htoAux; rw [← h]; exact ⟨_, rfl⟩)
                      · unfold alphaCellLoad; exact sum_matchingLoad_of_notMem _ _ _ _
                          (by simp only [hz, ↓reduceIte]; rintro ⟨_, _, h⟩; apply htoAux; rw [← h]; exact ⟨_, rfl⟩)
                          (by rintro ⟨_, _, h⟩; apply htoAux; rw [← h]; exact ⟨_, rfl⟩)
              have hq0 : qIdLoad hd hm AF k x.1 c = 0 := by
                by_contra hne
                have hv := qIdLoad_valid hd hm AF k
                have hsym := hv.symm x.1 c hact; rw [← hsym] at hne
                unfold qIdLoad matchingLoad at hne
                split_ifs at hne with h1 _ h2 _
                · apply htoAux; rcases h1 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
                · exact hne rfl
                · apply htoAux; rcases h2 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
                · exact hne rfl
                · exact hne rfl
              have : ℓ x.1 c = 0 := by simp [ℓ, hs, auxLoad0, hold0, h0', halp0, hq0]
              omega
            have hsym := (term0Load_valid hd hm AF (fun _ => k)).symm x.1 c
              (by by_contra hn; have := hℓ_valid.off x.1 c hn; omega)
            rw [← hsym] at hterm_pos
            unfold term0Load matchingLoad at hterm_pos
            split_ifs at hterm_pos with h1 _ h2 _
            · exact h1
            · omega
            · exfalso; apply htoAux; rcases h2 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
            · omega
            · omega
          -- `ℓ` restricted to `Set.range (embOld0 ..).toFun` is locally constant by `hℓ_theta0`!
          let e0 := embOld0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
          have hlc_old0 : IsLocallyConstant (fun z : Set.range e0.toFun => ℓ z.1) := by
            have hcol_lc : IsLocallyConstant (fun z : Set.range e0.toFun =>
                theta0Color hd hm aT0 aT1 aU0 aU1 g (e0.homeoRange.symm z)) :=
              ((IsLocallyConstant.iff_continuous _).mpr (continuous_theta0Color hd hm aT0 aT1 aU0 aU1 g)).comp_continuous
                e0.homeoRange.symm.continuous
            have hEq : (fun z : Set.range e0.toFun => ℓ z.1) =
                (fun c0 c' => if c0 = c' then k else 0) ∘
                (fun z : Set.range e0.toFun => theta0Color hd hm aT0 aT1 aU0 aU1 g (e0.homeoRange.symm z)) := by
              funext z c'
              have hz : z.1 = e0.toFun (e0.homeoRange.symm z) :=
                congrArg Subtype.val (e0.homeoRange.apply_symm_apply z).symm
              rw [hz]; exact hℓ_theta0 hs (e0.homeoRange.symm z) c'
            rw [hEq]; exact hcol_lc.comp _
          have hev_old0 := (IsLocallyConstant.iff_eventually_eq _).mp hlc_old0 ⟨AF.G.turn c x.1, hmemOld0⟩
          rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev_old0
          have hcont : Continuous (fun y : auxSet hd hm AF => AF.G.turn c y.1) :=
            (AF.G.turn c).continuous.comp continuous_subtypeVal
          filter_upwards [hev_ℓ,
            hcont.continuousAt.preimage_mem_nhds (e0.rangeClopen.2.isOpen.mem_nhds hmemOld0),
            hcont.continuousAt.preimage_mem_nhds hev_old0] with y hyℓ hyOld0 hyVal
          have hpos_y : 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
          simp only [maskedNb, hpos, hpos_y, ↓reduceIte]
          exact hyVal ⟨AF.G.turn c y.1, hyOld0⟩ rfl
        | true =>
          have hmemOld1 : AF.G.turn c x.1 ∈ Set.range (embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun := by
            have hact : x.1 ∈ AF.G.active c := by by_contra hn; have := hℓ_valid.off x.1 c hn; omega
            have hterm_pos : 0 < term1Load hd hm AF (fun _ => k) x.1 c := by
              by_contra h0; push Not at h0; have h0' : term1Load hd hm AF (fun _ => k) x.1 c = 0 := Nat.eq_zero_of_le_zero h0
              have hold0 : combineOldLoads hd hm AF ℓT0 ℓT1 (borelPhaseLoadU hd hm true k) (borelPhaseLoadU hd hm true k) x.1 c = 0 := by
                rcases x.2 with ⟨aux, hEq⟩
                rw [← hEq]; dsimp only [combineOldLoads]
                rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
                    embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
                    embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
                    embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
              have hb0 : betaLoad hd hm AF k x.1 c = 0 := by
                by_contra hne
                have hv := betaLoad_valid hd hm AF k; have hsym := hv.symm x.1 c hact; rw [← hsym] at hne
                unfold betaLoad matchingLoad at hne
                split_ifs at hne with h1 _ h2 _
                · apply htoAux; rcases h1 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
                · exact hne rfl
                · apply htoAux; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [← h] <;> exact ⟨_, rfl⟩
                · exact hne rfl
                · exact hne rfl
              have hg0 : gammaLoad hd hm AF k x.1 c = 0 := by
                by_contra hne
                have hv := gammaLoad_valid hd hm AF k; have hsym := hv.symm x.1 c hact; rw [← hsym] at hne
                unfold gammaLoad matchingLoad at hne
                split_ifs at hne with h1 _ h2 _
                · apply htoAux; rcases h1 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
                · exact hne rfl
                · apply htoAux; rcases h2 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
                · exact hne rfl
                · exact hne rfl
              have : ℓ x.1 c = 0 := by simp [ℓ, hs, auxLoad1, hold0, h0', hb0, hg0]
              omega
            have hsym := (term1Load_valid hd hm AF (fun _ => k)).symm x.1 c hact
            rw [← hsym] at hterm_pos
            unfold term1Load matchingLoad at hterm_pos
            split_ifs at hterm_pos with h1 _ h2 _
            · exfalso; apply htoAux; rcases h1 with ⟨_, h⟩; rw [← h]; exact ⟨_, rfl⟩
            · omega
            · exact h2
            · omega
            · omega
          let e1 := embOld1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)
          have hlc_old1 : IsLocallyConstant (fun z : Set.range e1.toFun => ℓ z.1) := by
            have hcol_lc : IsLocallyConstant (fun z : Set.range e1.toFun =>
                theta1Color hd hm aT0 aT1 aU0 aU1 g (e1.homeoRange.symm z)) :=
              ((IsLocallyConstant.iff_continuous _).mpr (continuous_theta1Color hd hm aT0 aT1 aU0 aU1 g)).comp_continuous
                e1.homeoRange.symm.continuous
            have hEq : (fun z : Set.range e1.toFun => ℓ z.1) =
                (fun c0 c' => if c0 = c' then k else 0) ∘
                (fun z : Set.range e1.toFun => theta1Color hd hm aT0 aT1 aU0 aU1 g (e1.homeoRange.symm z)) := by
              funext z c'
              have hz : z.1 = e1.toFun (e1.homeoRange.symm z) :=
                congrArg Subtype.val (e1.homeoRange.apply_symm_apply z).symm
              rw [hz]; exact hℓ_theta1 hs (e1.homeoRange.symm z) c'
            rw [hEq]; exact hcol_lc.comp _
          have hev_old1 := (IsLocallyConstant.iff_eventually_eq _).mp hlc_old1 ⟨AF.G.turn c x.1, hmemOld1⟩
          rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev_old1
          have hcont : Continuous (fun y : auxSet hd hm AF => AF.G.turn c y.1) :=
            (AF.G.turn c).continuous.comp continuous_subtypeVal
          filter_upwards [hev_ℓ,
            hcont.continuousAt.preimage_mem_nhds (e1.rangeClopen.2.isOpen.mem_nhds hmemOld1),
            hcont.continuousAt.preimage_mem_nhds hev_old1] with y hyℓ hyOld1 hyVal
          have hpos_y : 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
          simp only [maskedNb, hpos, hpos_y, ↓reduceIte]
          exact hyVal ⟨AF.G.turn c y.1, hyOld1⟩ rfl
    · filter_upwards [hev_ℓ] with y hyℓ
      have hnot_y : ¬ 0 < ℓ y.1 c := by have hEq : ℓ y.1 c = ℓ x.1 c := congrFun hyℓ c; rw [hEq]; exact hpos
      simp [maskedNb, hpos, hnot_y]
  refine ⟨fun j => ?_, ?_⟩
  · have hEq : (fun x : oldPiece hd hm AF j => inst x.1) =
        (fun p => ColorGraph.blockInstAt k p.1 p.2) ∘ (fun x : oldPiece hd hm AF j => (ℓ x.1, maskedNb x.1)) := by
      funext x; exact hinst_eq x.1
    rw [hEq]; exact ((hℓ_old j).prodMk (hnb_old j)).comp _
  · have hEq : (fun x : auxSet hd hm AF => inst x.1) =
        (fun p => ColorGraph.blockInstAt k p.1 p.2) ∘ (fun x : auxSet hd hm AF => (ℓ x.1, maskedNb x.1)) := by
      funext x; exact hinst_eq x.1
    rw [hEq]; exact (hℓ_aux.prodMk hnb_aux).comp _


end BaireOneAttainment
end ConcreteParams
end SpectraVerification
end Theorem1
end Paper3
