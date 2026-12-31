import Paper3.Thm1BaireInst

/-!
# Paper 3, §8.3: One-sided Baire class 1 attainment (`mem_baireSide_of_mem_T`)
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

/-- Helper: the §8.1 combined load `ℓ_s` satisfies `∑ c, ℓ_s x c = k` on side `s` and `≤ k` everywhere! -/
theorem combine_sum_eq_and_le (s : Bool) (k : ℕ)
    {ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓU0 : SpU0 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    {ℓU1 : SpU1 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    (hT0v : (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.ValidLoad ℓT0)
    (hT1v : (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.ValidLoad ℓT1)
    (hU0v : (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.ValidLoad ℓU0)
    (hU1v : (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.ValidLoad ℓU1)
    (hT0_nt : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓT0 x c = k)
    (hT0_tm : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓT0 x c = 0)
    (hT0_le : ∀ x, ∑ c : Fin (d + 1), ℓT0 x c ≤ k)
    (hT1_nt : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓT1 x c = k)
    (hT1_tm : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓT1 x c = 0)
    (hT1_le : ∀ x, ∑ c : Fin (d + 1), ℓT1 x c ≤ k)
    (hU0_nt : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓU0 x c = k)
    (hU0_tm : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓU0 x c = 0)
    (hU0_le : ∀ x, ∑ c : Fin (d + 1), ℓU0 x c ≤ k)
    (hU1_nt : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓU1 x c = k)
    (hU1_tm : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓU1 x c = 0)
    (hU1_le : ∀ x, ∑ c : Fin (d + 1), ℓU1 x c ≤ k) :
    let ℓ := fun x c => combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 x c +
      (if s = false then auxLoad0 hd hm AF k x c else auxLoad1 hd hm AF k x c)
    AF.G.ValidLoad ℓ ∧
    (∀ x, AF.G.side x = s → ∑ c : Fin (d + 1), ℓ x c = k) ∧
    (∀ x, x ∈ auxSet hd hm AF → ∑ c : Fin (d + 1), ℓ x c = k) ∧
    (∀ x, ∑ c : Fin (d + 1), ℓ x c ≤ k) := by
  intro ℓ
  have hcov := combine_coversLoad hd hm AF s k hT0v hT1v hU0v hU1v
    hT0_nt hT0_tm hT0_le hT1_nt hT1_tm hT1_le hU0_nt hU0_tm hU0_le hU1_nt hU1_tm hU1_le
  -- Note: `combine_coversLoad` proved `∑ c, ℓ x c = k` on side `s` and `≤ k` on side `!s`,
  -- AND `auxLoad0`/`auxLoad1` sum to `k` on ALL of `auxSet` while `combineOldLoads` is `0` there!
  have haux_sum : ∀ x, x ∈ auxSet hd hm AF → ∑ c : Fin (d + 1), ℓ x c = k := by
    rintro x ⟨aux, rfl⟩
    have hold : ∑ c : Fin (d + 1), combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 (Sum.inr aux) c = 0 := by
      have h0 : ∀ c, embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h1 : ∀ c, embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h2 : ∀ c, embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU0 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h3 : ∀ c, embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU1 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      simp [combineOldLoads, h0, h1, h2, h3]
    rw [show (∑ c, ℓ (Sum.inr aux) c) = (∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 (Sum.inr aux) c) +
        ∑ c, (if s = false then auxLoad0 hd hm AF k (Sum.inr aux) c else auxLoad1 hd hm AF k (Sum.inr aux) c) from
      Finset.sum_add_distrib, hold, zero_add]
    cases s with
    | false =>
      simp only [↓reduceIte, auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
      rw [sum_alpha_eval hd hm AF (fun _ _ => k) (Sum.inr aux)]
      rcases aux with ((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1) <;> simp
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval,
        sum_betaLoad_eval, sum_gammaLoad_eval]
      rcases aux with ((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1) <;> simp
  have hside_eq : ∀ x, AF.G.side x = s → ∑ c : Fin (d + 1), ℓ x c = k := by
    intro x hx
    rw [side_eq] at hx
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
    · have hcomb : ∑ c : Fin (d + 1), combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          (Sum.inl (Sum.inl (Sum.inl xT0))) c = ∑ c, ℓT0 xT0 c := by
        change ∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0) c = _
        dsimp only [combineOldLoads]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [embedOldLoad_apply_mem (embT0 ..),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]; omega
      rw [show (∑ c, ℓ _ c) = (∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 _ c) +
          ∑ c, (if s = false then auxLoad0 hd hm AF k _ c else auxLoad1 hd hm AF k _ c) from Finset.sum_add_distrib, hcomb]
      cases s with
      | false =>
        simp only [↓reduceIte, auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
        rw [sum_alpha_eval hd hm AF (fun _ _ => k)]
        by_cases htm : (xT0.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓT0 xT0 c = 0 := Finset.sum_eq_zero fun c _ => hT0_tm xT0 hx htm c
          have hm' : xT0 ∈ termSetT hd hm aT0 aT1 g false := htm; simp [h0, hm']
        · have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xT0.1.1 RWord.nil).2.1.2; omega
          have hm' : xT0 ∉ termSetT hd hm aT0 aT1 g false := htm; simp [hT0_nt xT0 hx hnt, hm']
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval,
          sum_betaLoad_eval, sum_gammaLoad_eval]
        have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT0.1.1 RWord.nil).2.1.2
          have hne : (xT0.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide false (xT0.1.1 RWord.nil).2.1 = true at hx; simp [levelSide, h] at hx
          omega
        simp [hT0_nt xT0 hx hnt]
    · have hcomb : ∑ c : Fin (d + 1), combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          (Sum.inl (Sum.inl (Sum.inr xT1))) c = ∑ c, ℓT1 xT1 c := by
        change ∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1) c = _
        dsimp only [combineOldLoads]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embT1 ..),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]; omega
      rw [show (∑ c, ℓ _ c) = (∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 _ c) +
          ∑ c, (if s = false then auxLoad0 hd hm AF k _ c else auxLoad1 hd hm AF k _ c) from Finset.sum_add_distrib, hcomb]
      cases s with
      | false =>
        simp only [↓reduceIte, auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
        rw [sum_alpha_eval hd hm AF (fun _ _ => k)]
        have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT1.1.1 RWord.nil).2.1.2
          have hne : (xT1.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide true (xT1.1.1 RWord.nil).2.1 = false at hx; simp [levelSide, h] at hx
          omega
        simp [hT1_nt xT1 hx hnt]
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval,
          sum_betaLoad_eval, sum_gammaLoad_eval]
        by_cases htm : (xT1.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓT1 xT1 c = 0 := Finset.sum_eq_zero fun c _ => hT1_tm xT1 hx htm c
          have hm' : xT1 ∈ termSetT hd hm aT0 aT1 g true := htm; simp [h0, hm']
        · have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xT1.1.1 RWord.nil).2.1.2; omega
          have hm' : xT1 ∉ termSetT hd hm aT0 aT1 g true := htm; simp [hT1_nt xT1 hx hnt, hm']
    · have hcomb : ∑ c : Fin (d + 1), combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          (Sum.inl (Sum.inr (Sum.inl xU0))) c = ∑ c, ℓU0 xU0 c := by
        change ∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0) c = _
        dsimp only [combineOldLoads]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embU0 ..),
            embedOldLoad_apply_notMem (embU1 ..) _ (fun _ h => by cases h)]; omega
      rw [show (∑ c, ℓ _ c) = (∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 _ c) +
          ∑ c, (if s = false then auxLoad0 hd hm AF k _ c else auxLoad1 hd hm AF k _ c) from Finset.sum_add_distrib, hcomb]
      cases s with
      | false =>
        simp only [↓reduceIte, auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
        rw [sum_alpha_eval hd hm AF (fun _ _ => k)]
        by_cases htm : (xU0.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓU0 xU0 c = 0 := Finset.sum_eq_zero fun c _ => hU0_tm xU0 hx htm c
          have hm' : xU0 ∈ termSetU hd hm aU0 aU1 g false := htm; simp [h0, hm']
        · have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xU0.1.1 RWord.nil).2.1.2; omega
          have hm' : xU0 ∉ termSetU hd hm aU0 aU1 g false := htm; simp [hU0_nt xU0 hx hnt, hm']
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval,
          sum_betaLoad_eval, sum_gammaLoad_eval]
        have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU0.1.1 RWord.nil).2.1.2
          have hne : (xU0.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide false (xU0.1.1 RWord.nil).2.1 = true at hx; simp [levelSide, h] at hx
          omega
        simp [hU0_nt xU0 hx hnt]
    · have hcomb : ∑ c : Fin (d + 1), combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          (Sum.inl (Sum.inr (Sum.inr xU1))) c = ∑ c, ℓU1 xU1 c := by
        change ∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1
          ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1) c = _
        dsimp only [combineOldLoads]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [embedOldLoad_apply_notMem (embT0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embT1 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_notMem (embU0 ..) _ (fun _ h => by cases h),
            embedOldLoad_apply_mem (embU1 ..)]; omega
      rw [show (∑ c, ℓ _ c) = (∑ c, combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 _ c) +
          ∑ c, (if s = false then auxLoad0 hd hm AF k _ c else auxLoad1 hd hm AF k _ c) from Finset.sum_add_distrib, hcomb]
      cases s with
      | false =>
        simp only [↓reduceIte, auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
        rw [sum_alpha_eval hd hm AF (fun _ _ => k)]
        have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU1.1.1 RWord.nil).2.1.2
          have hne : (xU1.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide true (xU1.1.1 RWord.nil).2.1 = false at hx; simp [levelSide, h] at hx
          omega
        simp [hU1_nt xU1 hx hnt]
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval,
          sum_betaLoad_eval, sum_gammaLoad_eval]
        by_cases htm : (xU1.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓU1 xU1 c = 0 := Finset.sum_eq_zero fun c _ => hU1_tm xU1 hx htm c
          have hm' : xU1 ∈ termSetU hd hm aU0 aU1 g true := htm; simp [h0, hm']
        · have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xU1.1.1 RWord.nil).2.1.2; omega
          have hm' : xU1 ∉ termSetU hd hm aU0 aU1 g true := htm; simp [hU1_nt xU1 hx hnt, hm']
    · exact haux_sum _ ⟨aux, rfl⟩
  refine ⟨hcov.toValidLoad, hside_eq, haux_sum, fun x => ?_⟩
  by_cases hs : AF.G.side x = s
  · exact (hside_eq x hs).le
  · refine hcov.target x ?_
    cases h : AF.G.side x <;> cases s
    · exact (hs h).elim
    · rfl
    · rfl
    · exact (hs h).elim

/-- **§8.3 (one-sided Baire class 1)**: Every `k ∈ T_s` lies in `AFm.G.baireSide s`! -/
theorem mem_baireSide_of_mem_T {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1)
    (AFm : AssembledForest hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M))
    (s : Bool) {k : ℕ} (hk : k ∈ (if s = false then T0 else T1)) :
    k ∈ AFm.G.baireSide s := by
  have hdT0 : d ∈ T0 := hadm.u0_le_t0 (hadm.m_le_u0 hadm.d_mem)
  have hdT1 : d ∈ T1 := hadm.u1_le_t1 (hadm.m_le_u1 hadm.d_mem)
  obtain ⟨ℓT0, hT0v, hT0lc, hT0nt, hT0tm, hT0le⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) false s hk
  obtain ⟨ℓT1, hT1v, hT1lc, hT1nt, hT1tm, hT1le⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) true s hk
  have hU0p := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := false) s k
  have hU1p := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := true) s k
  let ℓ := fun x c => combineOldLoads hd hm AFm ℓT0 ℓT1 (borelPhaseLoadU hd hm s k) (borelPhaseLoadU hd hm s k) x c +
    (if s = false then auxLoad0 hd hm AFm k x c else auxLoad1 hd hm AFm k x c)
  obtain ⟨hℓv, hℓsrc, _, hℓle⟩ := combine_sum_eq_and_le hd hm AFm s k
    hT0v hT1v (borelPhaseLoadU_valid hd hm s k) (borelPhaseLoadU_valid hd hm s k)
    hT0nt hT0tm hT0le hT1nt hT1tm hT1le hU0p.1 hU0p.2.1 hU0p.2.2 hU1p.1 hU1p.2.1 hU1p.2.2
  obtain ⟨hinst_old, hinst_aux⟩ := phaseCombinedInst_rel_lc hd hm AFm s k hT0v hT1v hT0lc hT1lc hT0tm hT1tm
  let inst := AFm.G.instOfLoad k ℓ
  have hcov : AFm.G.CoversSide s k inst :=
    ⟨AFm.G.instOfLoad_isMatching hℓv hℓle,
     fun x r hx => AFm.G.instOfLoad_isSome_of_sum_eq hℓv hℓle (hℓsrc x hx) r⟩
  have : CompactSpace _ := AFm.hCantor.compact
  refine ⟨inst, hcov, baireOne_of_fSigma_fibers AFm.hCantor.clopenBasis fun a => ?_⟩
  have hEq : inst ⁻¹' {a} =
      (⋃ j : Fin 3, Subtype.val '' ((fun x : oldPiece hd hm AFm j => inst x.1) ⁻¹' {a})) ∪
      Subtype.val '' ((fun x : auxSet hd hm AFm => inst x.1) ⁻¹' {a}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion, Set.mem_image, Subtype.exists]
    constructor
    · intro hx
      rcases mem_oldPiece_or_aux hd hm AFm x with ⟨j, hj⟩ | haux
      · left; exact ⟨j, x, hj, hx, rfl⟩
      · right; exact ⟨x, haux, hx, rfl⟩
    · rintro (⟨_, _, _, hx, rfl⟩ | ⟨_, _, hx, rfl⟩) <;> exact hx
  rw [hEq]
  refine (IsFSigma.iUnion fun j => isFSigma_of_rel_closed (isFSigma_oldPiece hd hm AFm j)
    ((hinst_old j).isClopen_fiber a).isClosed).union
    (isFSigma_of_rel_closed (IsFSigma.of_isClosed (isClopen_auxSet hd hm AFm).isClosed)
      (hinst_aux.isClopen_fiber a).isClosed)


end BaireOneAttainment
end ConcreteParams
end SpectraVerification
end Theorem1
end Paper3
