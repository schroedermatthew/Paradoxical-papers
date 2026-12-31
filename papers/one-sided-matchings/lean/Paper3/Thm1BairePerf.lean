import Paper3.Thm1BaireCB

/-!
# Paper 3, §8.3: Perfect Baire class 1 attainment (`mem_bairePerfect_of_mem_inter`)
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

/-- **§8.3 (perfect Baire class 1)**: Every `k ∈ T₀ ∩ T₁` lies in `AFm.G.bairePerfect`! -/
theorem mem_bairePerfect_of_mem_inter {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1)
    (AFm : AssembledForest hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M))
    {k : ℕ} (hk0 : k ∈ T0) (hk1 : k ∈ T1) :
    k ∈ AFm.G.bairePerfect := by
  have hdT0 : d ∈ T0 := hadm.u0_le_t0 (hadm.m_le_u0 hadm.d_mem)
  have hdT1 : d ∈ T1 := hadm.u1_le_t1 (hadm.m_le_u1 hadm.d_mem)
  let V := AssembledV hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) AFm.P
  obtain ⟨ℓT0_0, hT0v_0, hT0lc_0, hT0nt_0, hT0tm_0, hT0le_0⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) false false hk0
  obtain ⟨ℓT1_0, hT1v_0, hT1lc_0, hT1nt_0, hT1tm_0, hT1le_0⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) true false hk0
  obtain ⟨ℓT0_1, hT0v_1, hT0lc_1, hT0nt_1, hT0tm_1, hT0le_1⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) false true hk1
  obtain ⟨ℓT1_1, hT1v_1, hT1lc_1, hT1nt_1, hT1tm_1, hT1le_1⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) true true hk1
  have hU0p_0 := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := false) false k
  have hU1p_0 := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := true) false k
  have hU0p_1 := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := false) true k
  have hU1p_1 := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := true) true k
  let ℓ0 : V → Fin (d + 1) → ℕ := fun x c =>
    combineOldLoads hd hm AFm ℓT0_0 ℓT1_0 (borelPhaseLoadU hd hm false k) (borelPhaseLoadU hd hm false k) x c +
      auxLoad0 hd hm AFm k x c
  let ℓ1 : V → Fin (d + 1) → ℕ := fun x c =>
    combineOldLoads hd hm AFm ℓT0_1 ℓT1_1 (borelPhaseLoadU hd hm true k) (borelPhaseLoadU hd hm true k) x c +
      auxLoad1 hd hm AFm k x c
  obtain ⟨hℓ0v, hℓ0src, hℓ0aux, hℓ0le⟩ := combine_sum_eq_and_le hd hm AFm false k
    hT0v_0 hT1v_0 (borelPhaseLoadU_valid hd hm false k) (borelPhaseLoadU_valid hd hm false k)
    hT0nt_0 hT0tm_0 hT0le_0 hT1nt_0 hT1tm_0 hT1le_0 hU0p_0.1 hU0p_0.2.1 hU0p_0.2.2 hU1p_0.1 hU1p_0.2.1 hU1p_0.2.2
  obtain ⟨hℓ1v, hℓ1src, hℓ1aux, hℓ1le⟩ := combine_sum_eq_and_le hd hm AFm true k
    hT0v_1 hT1v_1 (borelPhaseLoadU_valid hd hm true k) (borelPhaseLoadU_valid hd hm true k)
    hT0nt_1 hT0tm_1 hT0le_1 hT1nt_1 hT1tm_1 hT1le_1 hU0p_1.1 hU0p_1.2.1 hU0p_1.2.2 hU1p_1.1 hU1p_1.2.1 hU1p_1.2.2
  let f : ColorGraph.Inst V (Fin (d + 1)) k := AFm.G.instOfLoad k ℓ0
  let gInst : ColorGraph.Inst V (Fin (d + 1)) k := AFm.G.instOfLoad k ℓ1
  have hf_match : AFm.G.IsMatching k f := AFm.G.instOfLoad_isMatching hℓ0v hℓ0le
  have hg_match : AFm.G.IsMatching k gInst := AFm.G.instOfLoad_isMatching hℓ1v hℓ1le
  have hf_cov : ∀ x r, AFm.G.side x = false → (f x r).isSome := fun x r hx =>
    AFm.G.instOfLoad_isSome_of_sum_eq hℓ0v hℓ0le (hℓ0src x hx) r
  have hg_cov : ∀ x r, AFm.G.side x = true → (gInst x r).isSome := fun x r hx =>
    AFm.G.instOfLoad_isSome_of_sum_eq hℓ1v hℓ1le (hℓ1src x hx) r
  have hf_aux_cov : ∀ x r, x ∈ auxSet hd hm AFm → (f x r).isSome := fun x r hx =>
    AFm.G.instOfLoad_isSome_of_sum_eq hℓ0v hℓ0le (hℓ0aux x hx) r
  have hg_aux_cov : ∀ x r, x ∈ auxSet hd hm AFm → (gInst x r).isSome := fun x r hx =>
    AFm.G.instOfLoad_isSome_of_sum_eq hℓ1v hℓ1le (hℓ1aux x hx) r
  obtain ⟨hf_old, hf_aux⟩ := phaseCombinedInst_rel_lc hd hm AFm false k hT0v_0 hT1v_0 hT0lc_0 hT1lc_0 hT0tm_0 hT1tm_0
  obtain ⟨hg_old, hg_aux⟩ := phaseCombinedInst_rel_lc hd hm AFm true k hT0v_1 hT1v_1 hT0lc_1 hT1lc_1 hT0tm_1 hT1tm_1
  refine baireOne_cbInst_of_rel_lc AFm.hCantor (oldPiece hd hm AFm) (auxSet hd hm AFm)
    (isClopen_auxSet hd hm AFm) (isClopen_oldPiece0 hd hm AFm).isClosed
    (isClosed_oldPiece1 hd hm AFm) (isOpen_oldPiece2 hd hm AFm)
    (mem_oldPiece_or_aux hd hm AFm) f gInst hf_match hg_match
    hf_cov hg_cov hf_aux_cov hg_aux_cov hf_old hg_old hf_aux hg_aux ?_
  -- Verify `oldPiece j` is closed under backward predecessor `pred`!
  intro j ⟨px, pr⟩ q hp hpr
  dsimp only at hp hpr
  have hnotAux_stays : ∀ (x : V) (c : Fin (d + 1)), x ∈ oldPiece hd hm AFm j →
      x ∈ AFm.G.active c → AFm.G.turn c x ∉ auxSet hd hm AFm → AFm.G.turn c x ∈ oldPiece hd hm AFm j := by
    intro x c hx hact hna
    fin_cases j
    · simp only [oldPiece] at hx ⊢
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rcases (AFm.oldT0_active a c).mp hact with ha | ⟨htm, rfl⟩
        · rw [AFm.oldT0_turn_old a c ha]; exact Or.inl ⟨_, rfl⟩
        · exfalso; apply hna; have h1 := (AFm.term0_edge (Sum.inl ⟨a, htm⟩)).2
          change AFm.G.turn _ ((embT0 ..).toFun a) = _ at h1; rw [h1]; exact ⟨_, rfl⟩
      · rcases (AFm.oldT1_active a c).mp hact with ha | ⟨htm, rfl⟩
        · rw [AFm.oldT1_turn_old a c ha]; exact Or.inr ⟨_, rfl⟩
        · exfalso; apply hna
          let c1 := theta1Color hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (Sum.inl ⟨a, htm⟩)
          have h1 := (AFm.term1_edge (Sum.inl ⟨a, htm⟩)).2
          have h2 := congrArg (AFm.G.turn c1) h1; rw [AFm.G.invol] at h2
          change _ = AFm.G.turn c1 ((embT1 ..).toFun a) at h2; rw [← h2]; exact ⟨_, rfl⟩
    · simp only [oldPiece] at hx ⊢
      rcases hx with ⟨a, hl, rfl⟩ | ⟨a, hl, rfl⟩
      · rcases (AFm.oldU0_active a c).mp hact with ha | ⟨htm, rfl⟩
        · rw [AFm.oldU0_turn_old a c ha]; exact Or.inl ⟨_, (isLimU_fullTurn_iff hd hm c a).mpr hl, rfl⟩
        · exfalso; apply hna; have h1 := (AFm.term0_edge (Sum.inr ⟨a, htm⟩)).2
          change AFm.G.turn _ ((embU0 ..).toFun a) = _ at h1; rw [h1]; exact ⟨_, rfl⟩
      · rcases (AFm.oldU1_active a c).mp hact with ha | ⟨htm, rfl⟩
        · rw [AFm.oldU1_turn_old a c ha]; exact Or.inr ⟨_, (isLimU_fullTurn_iff hd hm c a).mpr hl, rfl⟩
        · exfalso; apply hna
          let c1 := theta1Color hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (Sum.inr ⟨a, htm⟩)
          have h1 := (AFm.term1_edge (Sum.inr ⟨a, htm⟩)).2
          have h2 := congrArg (AFm.G.turn c1) h1; rw [AFm.G.invol] at h2
          change _ = AFm.G.turn c1 ((embU1 ..).toFun a) at h2; rw [← h2]; exact ⟨_, rfl⟩
    · simp only [oldPiece] at hx ⊢
      rcases hx with ⟨a, hpt, rfl⟩ | ⟨a, hpt, rfl⟩
      · rcases (AFm.oldU0_active a c).mp hact with ha | ⟨htm, rfl⟩
        · rw [AFm.oldU0_turn_old a c ha]; exact Or.inl ⟨_, fun hl => hpt ((isLimU_fullTurn_iff hd hm c a).mp hl), rfl⟩
        · exfalso; apply hna; have h1 := (AFm.term0_edge (Sum.inr ⟨a, htm⟩)).2
          change AFm.G.turn _ ((embU0 ..).toFun a) = _ at h1; rw [h1]; exact ⟨_, rfl⟩
      · rcases (AFm.oldU1_active a c).mp hact with ha | ⟨htm, rfl⟩
        · rw [AFm.oldU1_turn_old a c ha]; exact Or.inr ⟨_, fun hl => hpt ((isLimU_fullTurn_iff hd hm c a).mp hl), rfl⟩
        · exfalso; apply hna
          let c1 := theta1Color hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (Sum.inr ⟨a, htm⟩)
          have h1 := (AFm.term1_edge (Sum.inr ⟨a, htm⟩)).2
          have h2 := congrArg (AFm.G.turn c1) h1; rw [AFm.G.invol] at h2
          change _ = AFm.G.turn c1 ((embU1 ..).toFun a) at h2; rw [← h2]; exact ⟨_, rfl⟩
  by_cases hs : AFm.G.side px = false
  · simp only [hs, ↓reduceIte] at hpr
    cases hgx : gInst px pr with
    | none => rw [hgx] at hpr; cases hpr
    | some cr =>
      rw [hgx] at hpr; injection hpr with hq; subst hq
      have hact : px ∈ AFm.G.active cr.1 := (hg_match px pr cr.1 cr.2 hgx).1
      refine hnotAux_stays px cr.1 hp hact fun hqAux => ?_
      have hpos : 0 < ℓ1 px cr.1 := by
        by_contra h0; push Not at h0; have h0' : ℓ1 px cr.1 = 0 := Nat.eq_zero_of_le_zero h0
        have hblk : ColorGraph.blockInstAt k (ℓ1 px) (fun a => ℓ1 (AFm.G.turn a px)) pr = some cr := hgx
        unfold ColorGraph.blockInstAt at hblk; dsimp only at hblk
        split_ifs at hblk with hex ht
        · injection hblk with hcr
          have hcEq : (Fintype.equivFin (Fin (d + 1))).symm (Classical.choose hex) = cr.1 := congrArg Prod.fst hcr
          have ⟨h1, h2⟩ := Classical.choose_spec hex; rw [hcEq, h0'] at h2; omega
      have hsym : ℓ1 (AFm.G.turn cr.1 px) cr.1 = ℓ1 px cr.1 := hℓ1v.symm px cr.1 hact
      have hpos' : 0 < ℓ1 (AFm.G.turn cr.1 px) cr.1 := hsym.symm ▸ hpos
      have haux1_0 : auxLoad1 hd hm AFm k px cr.1 = 0 := by
        have hsum0 : ∑ c, auxLoad1 hd hm AFm k px c = 0 := by
          have hs0 : assembledSide hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) px = false := by
            rw [← side_eq]; exact hs
          simp only [auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval, sum_betaLoad_eval, sum_gammaLoad_eval]
          fin_cases j
          · simp only [oldPiece] at hp; rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
            · rfl
            · have hnt : a ∉ termSetT hd hm (genVec d T0) (genVec d T1) (genVec d M) true := fun htm => by
                have : (a.1.1 RWord.nil).2.1.1 = 2 * m := htm; change levelSide true _ = false at hs0; simp [levelSide, this] at hs0
              change ((if a ∈ termSetT hd hm (genVec d T0) (genVec d T1) (genVec d M) true then k else 0) + 0) + 0 = 0
              simp [hnt]
          · simp only [oldPiece] at hp; rcases hp with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
            · rfl
            · have hnt : a ∉ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) true := fun htm => by
                have : (a.1.1 RWord.nil).2.1.1 = 2 * m := htm; change levelSide true _ = false at hs0; simp [levelSide, this] at hs0
              change ((if a ∈ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) true then k else 0) + 0) + 0 = 0
              simp [hnt]
          · simp only [oldPiece] at hp; rcases hp with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
            · rfl
            · have hnt : a ∉ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) true := fun htm => by
                have : (a.1.1 RWord.nil).2.1.1 = 2 * m := htm; change levelSide true _ = false at hs0; simp [levelSide, this] at hs0
              change ((if a ∈ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) true then k else 0) + 0) + 0 = 0
              simp [hnt]
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ cr.1)).trans hsum0.le)
      have haux1_sym : auxLoad1 hd hm AFm k (AFm.G.turn cr.1 px) cr.1 = 0 :=
        ((auxLoad1_valid hd hm AFm k).symm px cr.1 hact).trans haux1_0
      have hold_0 : combineOldLoads hd hm AFm ℓT0_1 ℓT1_1 (borelPhaseLoadU hd hm true k) (borelPhaseLoadU hd hm true k)
          (AFm.G.turn cr.1 px) cr.1 = 0 := by
        rcases hqAux with ⟨aux, hEq⟩; rw [← hEq]; dsimp only [combineOldLoads]
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
      dsimp only [ℓ1] at hpos'
      rw [hold_0, haux1_sym] at hpos'; omega
  · have hs1 : AFm.G.side px = true := by cases h : AFm.G.side px; exact (hs h).elim; rfl
    simp only [hs] at hpr
    cases hfx : f px pr with
    | none => rw [hfx] at hpr; cases hpr
    | some cr =>
      rw [hfx] at hpr; injection hpr with hq; subst hq
      have hact : px ∈ AFm.G.active cr.1 := (hf_match px pr cr.1 cr.2 hfx).1
      refine hnotAux_stays px cr.1 hp hact fun hqAux => ?_
      have hpos : 0 < ℓ0 px cr.1 := by
        by_contra h0; push Not at h0; have h0' : ℓ0 px cr.1 = 0 := Nat.eq_zero_of_le_zero h0
        have hblk : ColorGraph.blockInstAt k (ℓ0 px) (fun a => ℓ0 (AFm.G.turn a px)) pr = some cr := hfx
        unfold ColorGraph.blockInstAt at hblk; dsimp only at hblk
        split_ifs at hblk with hex ht
        · injection hblk with hcr
          have hcEq : (Fintype.equivFin (Fin (d + 1))).symm (Classical.choose hex) = cr.1 := congrArg Prod.fst hcr
          have ⟨h1, h2⟩ := Classical.choose_spec hex; rw [hcEq, h0'] at h2; omega
      have hsym : ℓ0 (AFm.G.turn cr.1 px) cr.1 = ℓ0 px cr.1 := hℓ0v.symm px cr.1 hact
      have hpos' : 0 < ℓ0 (AFm.G.turn cr.1 px) cr.1 := hsym.symm ▸ hpos
      have haux0_0 : auxLoad0 hd hm AFm k px cr.1 = 0 := by
        have hsum0 : ∑ c, auxLoad0 hd hm AFm k px c = 0 := by
          have hs1' : assembledSide hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) px = true := by
            rw [← side_eq]; exact hs1
          simp only [auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
          rw [sum_alpha_eval hd hm AFm (fun _ _ => k) px]
          fin_cases j
          · simp only [oldPiece] at hp; rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
            · have hnt : a ∉ termSetT hd hm (genVec d T0) (genVec d T1) (genVec d M) false := fun htm => by
                have : (a.1.1 RWord.nil).2.1.1 = 2 * m := htm; change levelSide false _ = true at hs1'; simp [levelSide, this] at hs1'
              change ((if a ∈ termSetT hd hm (genVec d T0) (genVec d T1) (genVec d M) false then k else 0) + 0) + 0 = 0
              simp [hnt]
            · rfl
          · simp only [oldPiece] at hp; rcases hp with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
            · have hnt : a ∉ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) false := fun htm => by
                have : (a.1.1 RWord.nil).2.1.1 = 2 * m := htm; change levelSide false _ = true at hs1'; simp [levelSide, this] at hs1'
              change ((if a ∈ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) false then k else 0) + 0) + 0 = 0
              simp [hnt]
            · rfl
          · simp only [oldPiece] at hp; rcases hp with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
            · have hnt : a ∉ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) false := fun htm => by
                have : (a.1.1 RWord.nil).2.1.1 = 2 * m := htm; change levelSide false _ = true at hs1'; simp [levelSide, this] at hs1'
              change ((if a ∈ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) false then k else 0) + 0) + 0 = 0
              simp [hnt]
            · rfl
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ cr.1)).trans hsum0.le)
      have haux0_sym : auxLoad0 hd hm AFm k (AFm.G.turn cr.1 px) cr.1 = 0 :=
        ((auxLoad0_valid hd hm AFm k).symm px cr.1 hact).trans haux0_0
      have hold_0 : combineOldLoads hd hm AFm ℓT0_0 ℓT1_0 (borelPhaseLoadU hd hm false k) (borelPhaseLoadU hd hm false k)
          (AFm.G.turn cr.1 px) cr.1 = 0 := by
        rcases hqAux with ⟨aux, hEq⟩; rw [← hEq]; dsimp only [combineOldLoads]
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]
      dsimp only [ℓ0] at hpos'
      rw [hold_0, haux0_sym] at hpos'; omega

end BaireOneAttainment

end ConcreteParams
end SpectraVerification

end Theorem1
end Paper3
