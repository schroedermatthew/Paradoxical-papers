import Paper3.Thm1Combine

/-!
# Paper 3, §8.1: Verification of one-sided spectra (`clopenSide_eq`, `borelSide_eq`)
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

/-! ### 3. §8.1 Verification of `C_s(G) = U_s`, `B_s(G) = T_s`, `B(G) = T₀ ∩ T₁` -/

section ConcreteParams

variable {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1)
variable (AFm : AssembledForest hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M))

include hadm in
/-- **§8.1**: `C_s(G) = U_s` on the assembled forest! -/
theorem clopenSide_eq (s : Bool)
    (hdepth : ∀ n, n ∉ (if s = false then U0 else U1) → n < (d - 1) ^ (2 * m - 1)) :
    AFm.G.clopenSide s = (if s = false then (U0 : Set ℕ) else (U1 : Set ℕ)) := by
  have hdU0 : d ∈ U0 := hadm.m_le_u0 hadm.d_mem
  have hdU1 : d ∈ U1 := hadm.m_le_u1 hadm.d_mem
  have hdT0 : d ∈ T0 := hadm.u0_le_t0 hdU0
  have hdT1 : d ∈ T1 := hadm.u1_le_t1 hdU1
  ext k
  constructor
  · -- Negative direction: pull back to `U_{!s}` and apply `lemma6_source_test_U`!
    intro hk
    rw [AFm.G.mem_clopenSide_iff_load] at hk
    obtain ⟨ℓ, hcov, hlc⟩ := hk
    let ℓt := AFm.G.trimLoad s k ℓ
    have htv : AFm.G.ValidLoad ℓt := AFm.G.trimLoad_valid s k hcov.toValidLoad
    have htlc : IsLocallyConstant ℓt := AFm.G.trimLoad_lc s k hlc
    have htsum_le : ∀ x, ∑ c : Fin (d + 1), ℓt x c ≤ k := AFm.G.trimLoad_sum_le hcov
    have htle : ∀ x c, ℓt x c ≤ k := fun x c =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (htsum_le x)
    have htsrc : ∀ x, AFm.G.side x = s → ∑ c : Fin (d + 1), ℓt x c = k := fun x => AFm.G.trimLoad_source_eq hcov
    have hres : k ∈ (if s = false then U0 else U1) := by
      cases s with
      | false =>
        let spec := (partialBlockSpec d hd m hm (genVec d U0) (genVec d U1) (genVec d M) true).kTreeSpec
        let e := embU1 hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (P := AFm.P)
        let ℓpb := pullbackOldLoad e spec.toColorGraph ℓt
        refine lemma6_source_test_U hd hm false hdU0 hdU1
          (fun r => genVec_mem hdU0 r) (fun r => genVec_mem hdU1 r)
          (fun r => hadm.m_le_u0 (genVec_mem hadm.d_mem r))
          (fun r => hadm.m_le_u1 (genVec_mem hadm.d_mem r))
          hadm.comp_u0 hadm.comp_u1 hdepth ℓpb
          (pullbackOldLoad_valid e spec.toColorGraph AFm.G
            (fun x c h => (AFm.oldU1_active x c).mpr (Or.inl h)) AFm.oldU1_turn_old htv)
          (pullbackOldLoad_lc e spec.toColorGraph htlc)
          (pullbackOldLoad_le e spec.toColorGraph htle) ?_ ?_
        · intro x hx
          have hnt : x ∉ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) true := fun htm => by
            have : (x.1.1 RWord.nil).2.1.1 = 2 * m := htm; simp [levelSide, this] at hx
          rw [sum_pullbackOldLoad_eq e spec.toColorGraph AFm.G htv
            (fun c hc => ((AFm.oldU1_active x c).mp hc).resolve_right fun ⟨h, _⟩ => hnt h)]
          exact (htsrc (e.toFun x) (by rw [side_eq]; exact hx)).ge
        · intro x _
          exact (sum_pullbackOldLoad_le e spec.toColorGraph ℓt x).trans (htsum_le (e.toFun x))
      | true =>
        let spec := (partialBlockSpec d hd m hm (genVec d U0) (genVec d U1) (genVec d M) false).kTreeSpec
        let e := embU0 hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (P := AFm.P)
        let ℓpb := pullbackOldLoad e spec.toColorGraph ℓt
        refine lemma6_source_test_U hd hm true hdU0 hdU1
          (fun r => genVec_mem hdU0 r) (fun r => genVec_mem hdU1 r)
          (fun r => hadm.m_le_u0 (genVec_mem hadm.d_mem r))
          (fun r => hadm.m_le_u1 (genVec_mem hadm.d_mem r))
          hadm.comp_u0 hadm.comp_u1 hdepth ℓpb
          (pullbackOldLoad_valid e spec.toColorGraph AFm.G
            (fun x c h => (AFm.oldU0_active x c).mpr (Or.inl h)) AFm.oldU0_turn_old htv)
          (pullbackOldLoad_lc e spec.toColorGraph htlc)
          (pullbackOldLoad_le e spec.toColorGraph htle) ?_ ?_
        · intro x hx
          have hnt : x ∉ termSetU hd hm (genVec d U0) (genVec d U1) (genVec d M) false := fun htm => by
            have : (x.1.1 RWord.nil).2.1.1 = 2 * m := htm; simp [levelSide, this] at hx
          rw [sum_pullbackOldLoad_eq e spec.toColorGraph AFm.G htv
            (fun c hc => ((AFm.oldU0_active x c).mp hc).resolve_right fun ⟨h, _⟩ => hnt h)]
          exact (htsrc (e.toFun x) (by rw [side_eq]; exact hx)).ge
        · intro x _
          exact (sum_pullbackOldLoad_le e spec.toColorGraph ℓt x).trans (htsum_le (e.toFun x))
    cases s <;> exact hres
  · -- Positive direction: `k ∈ U_s ⊆ T_s`!
    intro hk
    have hkU : k ∈ (if s = false then U0 else U1) := by cases s <;> exact hk
    have hkT : k ∈ (if s = false then T0 else T1) := by
      cases s; exact hadm.u0_le_t0 hkU; exact hadm.u1_le_t1 hkU
    obtain ⟨ℓT0, hT0v, hT0lc, hT0nt, hT0tm, hT0le⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) false s hkT
    obtain ⟨ℓT1, hT1v, hT1lc, hT1nt, hT1tm, hT1le⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) true s hkT
    obtain ⟨ℓU0, hU0v, hU0lc, hU0nt, hU0tm, hU0le⟩ := exists_pos_clopen_load_U hd hm hdU0 hdU1 (genVec d M) false s hkU
    obtain ⟨ℓU1, hU1v, hU1lc, hU1nt, hU1tm, hU1le⟩ := exists_pos_clopen_load_U hd hm hdU0 hdU1 (genVec d M) true s hkU
    rw [AFm.G.mem_clopenSide_iff_load]
    refine ⟨_, combine_coversLoad hd hm AFm s k hT0v hT1v hU0v hU1v
      hT0nt hT0tm hT0le hT1nt hT1tm hT1le hU0nt hU0tm hU0le hU1nt hU1tm hU1le,
      locallyConstant_add_load (combineOldLoads_lc hd hm AFm hT0lc hT1lc hU0lc hU1lc) ?_⟩
    cases s; exact auxLoad0_lc hd hm AFm k; exact auxLoad1_lc hd hm AFm k

include hadm in
/-- **§8.1**: `B_s(G) = T_s` on the assembled forest! -/
theorem borelSide_eq
    [MeasurableSpace (AssembledV hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) AFm.P)]
    [BorelSpace (AssembledV hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) AFm.P)]
    (s : Bool)
    (hdepth : ∀ n, n ∉ (if s = false then T0 else T1) → n < (d - 1) ^ (2 * m - 1)) :
    AFm.G.borelSide s = (if s = false then (T0 : Set ℕ) else (T1 : Set ℕ)) := by
  have hdT0 : d ∈ T0 := hadm.u0_le_t0 (hadm.m_le_u0 hadm.d_mem)
  have hdT1 : d ∈ T1 := hadm.u1_le_t1 (hadm.m_le_u1 hadm.d_mem)
  ext k
  constructor
  · -- Negative direction: pull back to `T_{!s}` and apply `lemma6_source_test_T`!
    intro hk
    rw [AFm.G.mem_borelSide_iff_load] at hk
    obtain ⟨ℓ, hcov, hb⟩ := hk
    let ℓt := AFm.G.trimLoad s k ℓ
    have htv : AFm.G.ValidLoad ℓt := AFm.G.trimLoad_valid s k hcov.toValidLoad
    have htb : IsBorelMap ℓt := AFm.G.trimLoad_borel s k hb
    have htsum_le : ∀ x, ∑ c : Fin (d + 1), ℓt x c ≤ k := AFm.G.trimLoad_sum_le hcov
    have htle : ∀ x c, ℓt x c ≤ k := fun x c =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (htsum_le x)
    have htsrc : ∀ x, AFm.G.side x = s → ∑ c : Fin (d + 1), ℓt x c = k := fun x => AFm.G.trimLoad_source_eq hcov
    have hres : k ∈ (if s = false then T0 else T1) := by
      cases s with
      | false =>
        let spec := (partialBlockSpec d hd m hm (genVec d T0) (genVec d T1) (genVec d M) true).visTreeSpec
        let e := embT1 hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (P := AFm.P)
        let ℓpb := pullbackOldLoad e spec.toColorGraph ℓt
        let mSpec : MeasurableSpace (FullTree spec) := borel (FullTree spec)
        have hBSpec : @BorelSpace (FullTree spec) _ mSpec := @BorelSpace.mk _ _ mSpec rfl
        refine @lemma6_source_test_T d m k d d d _ hd hm T0 T1 false hdT0 hdT1
          (genVec d T0) (genVec d T1) (genVec d M)
          (fun r => genVec_mem hdT0 r) (fun r => genVec_mem hdT1 r)
          (fun r => hadm.u0_le_t0 (hadm.m_le_u0 (genVec_mem hadm.d_mem r)))
          (fun r => hadm.u1_le_t1 (hadm.m_le_u1 (genVec_mem hadm.d_mem r)))
          hadm.comp_t0 hadm.comp_t1 hdepth mSpec hBSpec ℓpb
          (pullbackOldLoad_valid e spec.toColorGraph AFm.G
            (fun x c h => (AFm.oldT1_active x c).mpr (Or.inl h)) AFm.oldT1_turn_old htv)
          (@pullbackOldLoad_borel _ _ _ _ _ _ mSpec hBSpec _ _ e spec.toColorGraph _ htb)
          (pullbackOldLoad_le e spec.toColorGraph htle) ?_ ?_
        · intro x hx
          have hnt : x ∉ termSetT hd hm (genVec d T0) (genVec d T1) (genVec d M) true := fun htm => by
            have : (x.1.1 RWord.nil).2.1.1 = 2 * m := htm; simp [levelSide, this] at hx
          rw [sum_pullbackOldLoad_eq e spec.toColorGraph AFm.G htv
            (fun c hc => ((AFm.oldT1_active x c).mp hc).resolve_right fun ⟨h, _⟩ => hnt h)]
          exact (htsrc (e.toFun x) (by rw [side_eq]; exact hx)).ge
        · intro x _
          exact (sum_pullbackOldLoad_le e spec.toColorGraph ℓt x).trans (htsum_le (e.toFun x))
      | true =>
        let spec := (partialBlockSpec d hd m hm (genVec d T0) (genVec d T1) (genVec d M) false).visTreeSpec
        let e := embT0 hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) (P := AFm.P)
        let ℓpb := pullbackOldLoad e spec.toColorGraph ℓt
        let mSpec : MeasurableSpace (FullTree spec) := borel (FullTree spec)
        have hBSpec : @BorelSpace (FullTree spec) _ mSpec := @BorelSpace.mk _ _ mSpec rfl
        refine @lemma6_source_test_T d m k d d d _ hd hm T0 T1 true hdT0 hdT1
          (genVec d T0) (genVec d T1) (genVec d M)
          (fun r => genVec_mem hdT0 r) (fun r => genVec_mem hdT1 r)
          (fun r => hadm.u0_le_t0 (hadm.m_le_u0 (genVec_mem hadm.d_mem r)))
          (fun r => hadm.u1_le_t1 (hadm.m_le_u1 (genVec_mem hadm.d_mem r)))
          hadm.comp_t0 hadm.comp_t1 hdepth mSpec hBSpec ℓpb
          (pullbackOldLoad_valid e spec.toColorGraph AFm.G
            (fun x c h => (AFm.oldT0_active x c).mpr (Or.inl h)) AFm.oldT0_turn_old htv)
          (@pullbackOldLoad_borel _ _ _ _ _ _ mSpec hBSpec _ _ e spec.toColorGraph _ htb)
          (pullbackOldLoad_le e spec.toColorGraph htle) ?_ ?_
        · intro x hx
          have hnt : x ∉ termSetT hd hm (genVec d T0) (genVec d T1) (genVec d M) false := fun htm => by
            have : (x.1.1 RWord.nil).2.1.1 = 2 * m := htm; simp [levelSide, this] at hx
          rw [sum_pullbackOldLoad_eq e spec.toColorGraph AFm.G htv
            (fun c hc => ((AFm.oldT0_active x c).mp hc).resolve_right fun ⟨h, _⟩ => hnt h)]
          exact (htsrc (e.toFun x) (by rw [side_eq]; exact hx)).ge
        · intro x _
          exact (sum_pullbackOldLoad_le e spec.toColorGraph ℓt x).trans (htsum_le (e.toFun x))
    cases s <;> exact hres
  · -- Positive direction: `k ∈ T_s` using `exists_pos_clopen_load_T` + `borelPhaseLoadU`!
    intro hk
    have hkT : k ∈ (if s = false then T0 else T1) := by cases s <;> exact hk
    obtain ⟨ℓT0, hT0v, hT0lc, hT0nt, hT0tm, hT0le⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) false s hkT
    obtain ⟨ℓT1, hT1v, hT1lc, hT1nt, hT1tm, hT1le⟩ := exists_pos_clopen_load_T hd hm hdT0 hdT1 (genVec d M) true s hkT
    have hU0p := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := false) s k
    have hU1p := borelPhaseLoadU_props hd hm (a0 := genVec d U0) (a1 := genVec d U1) (g := genVec d M) (i := true) s k
    let : MeasurableSpace (SpU0 hd hm (genVec d U0) (genVec d U1) (genVec d M)) := borel _
    have : BorelSpace (SpU0 hd hm (genVec d U0) (genVec d U1) (genVec d M)) := ⟨rfl⟩
    let : MeasurableSpace (SpU1 hd hm (genVec d U0) (genVec d U1) (genVec d M)) := borel _
    have : BorelSpace (SpU1 hd hm (genVec d U0) (genVec d U1) (genVec d M)) := ⟨rfl⟩
    rw [AFm.G.mem_borelSide_iff_load]
    refine ⟨_, combine_coversLoad hd hm AFm s k hT0v hT1v (borelPhaseLoadU_valid hd hm s k) (borelPhaseLoadU_valid hd hm s k)
      hT0nt hT0tm hT0le hT1nt hT1tm hT1le hU0p.1 hU0p.2.1 hU0p.2.2 hU1p.1 hU1p.2.1 hU1p.2.2,
      isBorelMap_add_load
        (isBorelMap_add_load (isBorelMap_add_load (isBorelMap_add_load
          (IsBorelMap.of_lc (embedOldLoad_lc _ hT0lc))
          (IsBorelMap.of_lc (embedOldLoad_lc _ hT1lc)))
          (embedOldLoad_borel _ (borelPhaseLoadU_borel hd hm (i := false) s k)))
          (embedOldLoad_borel _ (borelPhaseLoadU_borel hd hm (i := true) s k)))
        (IsBorelMap.of_lc (by cases s; exact auxLoad0_lc hd hm AFm k; exact auxLoad1_lc hd hm AFm k))⟩


end ConcreteParams
end SpectraVerification
end Theorem1
end Paper3
