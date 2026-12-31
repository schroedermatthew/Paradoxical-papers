import Paper3.InvProbBridge

/-!
# Paper 3, §9.1: Level-free three-block tree specs and positive one-sided/perfect loads
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace InvariantProb

open TreeSpec BlockTreeSpec PartialForests TreeMarkov Charges TableAlgebra Theorem1

/-! ### 4. §9.1: Level-free three-block spaces and Theorem 8 -/

section Theorem8Section

/-- Level-free three-block `BlockTreeSpec d` (§9.1): two vertex types (`Bool`), exact degree `d`,
all admissible nonterminal lists for `(a₀, a₁, g)`. -/
@[reducible] def flatThreeBlockSpec (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    {p0 p1 pg : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) : BlockTreeSpec d where
  Col := Fin (d + 1)
  VType := Bool
  side := id
  Vis := ThreeBox a0 a1 g
  visStar := {st | ∃ (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeBox a0 a1 g),
    Function.Injective C ∧ VisAdmissible a0 a1 g st.1 (fun r => visBoxVal (V r)) ∧
    st = mkFlatStar st.1 C V}
  nonempty_visStar := by
    let C : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
    let V : Fin d → ThreeBox a0 a1 g := pairFullVecBox hd (visBoxZero _)
    refine ⟨mkFlatStar false C V, C, V, fun i j h => Fin.ext (by simpa [C] using Fin.ext_iff.mp h),
      ?_, rfl⟩
    have hsum := sum_pairFullVecBox hd (visBoxZero (ThreeTotal a0 a1 g))
    refine ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inr i)),
      fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i),
      fun i => (show ∑ r : Fin d, visBoxVal (V r) (Sum.inr (Sum.inl i)) = a1 i by
        simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))).le⟩
  visStar_bipartite := by
    rintro ⟨s0, f0⟩ ⟨C, V, _, _, hst⟩ c t' v hm
    have hf0 : f0 = (mkFlatStar s0 C V).2 := congrArg Prod.snd hst
    rw [hf0] at hm; dsimp only [mkFlatStar] at hm
    split_ifs at hm with h
    exact (Prod.mk.inj (Sum.inr.inj hm)).1.symm
  visStar_deg := by
    rintro ⟨s0, f0⟩ ⟨C, V, hC, _, hst⟩
    have hf0 : f0 = (mkFlatStar s0 C V).2 := congrArg Prod.snd hst
    change 2 ≤ (Finset.univ.filter fun c => (f0 c).isRight).card ∧
           (Finset.univ.filter fun c => (f0 c).isRight).card ≤ d
    rw [hf0, mkFlatStar_active_card _ hC V]; omega
  visStar_extend := by
    rintro ⟨s0, f0⟩ ⟨C, V, hC, _, hst⟩ c t' v hm
    have hf0 : f0 = (mkFlatStar s0 C V).2 := congrArg Prod.snd hst
    have ht' : t' = !s0 := by
      rw [hf0] at hm; dsimp only [mkFlatStar] at hm; split_ifs at hm; exact (Prod.mk.inj (Sum.inr.inj hm)).1.symm
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C' := placeFirst (by omega : 1 ≤ d) c rest
    have hC' := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    let V' := pairFullVecBox hd v
    have hsum := sum_pairFullVecBox hd v
    have hadm : VisAdmissible a0 a1 g t' (fun r => visBoxVal (V' r)) := by
      refine ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inr i)), ?_⟩
      cases t'
      · exact ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i),
               fun i => (show ∑ r : Fin d, visBoxVal (V' r) (Sum.inr (Sum.inl i)) = a1 i by
                 simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))).le⟩
      · exact ⟨fun i => (show ∑ r : Fin d, visBoxVal (V' r) (Sum.inl i) = a0 i by
                 simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i)).le,
               fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))⟩
    refine ⟨mkFlatStar t' C' V', ⟨C', V', hC', hadm, rfl⟩, rfl, ?_⟩
    have hc0 : C' ⟨0, by omega⟩ = c := by simp [C', placeFirst]
    rw [← hc0, mkFlatStar_apply t' hC' V' ⟨0, by omega⟩]
    have hV0 : V' ⟨0, by omega⟩ = v := by simp [V', pairFullVecBox]
    rw [hV0, ht', Bool.not_not]

theorem flatThree_deg {d p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) :
    ∀ st ∈ (flatThreeBlockSpec d hd a0 a1 g).visStar,
      (Finset.univ.filter fun c => (st.2 c).isRight).card = d := by
  rintro ⟨s0, f0⟩ ⟨C, V, hC, _, hst⟩
  have hf0 : f0 = (mkFlatStar s0 C V).2 := congrArg Prod.snd hst
  change (Finset.univ.filter fun c => (f0 c).isRight).card = d
  rw [hf0]; exact mkFlatStar_active_card _ hC V

theorem flatThree_vis_regular {d p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) :
    (flatThreeBlockSpec d hd a0 a1 g).visTreeSpec.toColorGraph.Regular d :=
  (flatThreeBlockSpec d hd a0 a1 g).visTreeSpec.regular_toColorGraph (flatThree_deg hd a0 a1 g)

theorem flatThree_k_regular {d p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) :
    (flatThreeBlockSpec d hd a0 a1 g).kTreeSpec.toColorGraph.Regular d :=
  (flatThreeBlockSpec d hd a0 a1 g).kTreeSpec.regular_toColorGraph (by
    rintro st ⟨hvis, _⟩
    have hEq : (Finset.univ.filter fun c => (st.2 c).isRight) =
        Finset.univ.filter fun c => (((flatThreeBlockSpec d hd a0 a1 g).projStar st).2 c).isRight := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [projStar]
      cases st.2 c with | inl u => cases u; rfl | inr p => rfl
    rw [hEq]; exact flatThree_deg hd a0 a1 g _ hvis)

/-- Positive clopen one-sided & perfect spectra on `flatThreeBlockSpec.visTreeSpec` and `.kTreeSpec`. -/
theorem flatThree_pos_T {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {D0 D1 M : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (hdM : d ∈ M) :
    let spec := (flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).visTreeSpec
    (∀ s k, k ∈ (if s = false then D0 else D1) → k ∈ spec.toColorGraph.clopenSide s) ∧
    (∀ k, k ∈ M → k ∈ spec.toColorGraph.clopenPerfect) := by
  intro spec
  let bspec := flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)
  have hsum_coord : ∀ (b : ThreeIdx d d d) (x : FullTree spec),
      (∑ c : Fin (d + 1), flatCoordLoadT bspec rfl b x c) =
        ∑ c : Fin (d + 1), match (spec.bareStarAt x.1.1 RWord.nil).2 c with
          | Sum.inl () => 0 | Sum.inr (_, v) => visBoxVal v b := fun b x => by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hne_c : (RWord.nil : RWord (Fin (d + 1))).neighbor c = RWord.single c := RWord.neighbor_nil c
    have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · simp only [flatCoordLoadT, bareStarAt, hne_c, hew, h, ↓reduceIte]; rfl
    · simp [flatCoordLoadT, bareStarAt, h]
  have hsum_star : ∀ (x : FullTree spec) (b : ThreeIdx d d d),
      ∃ (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeBox (genVec d D0) (genVec d D1) (genVec d M)),
        Function.Injective C ∧ VisAdmissible (genVec d D0) (genVec d D1) (genVec d M) (x.1.1 RWord.nil).2.1 (fun r => visBoxVal (V r)) ∧
      (∑ c : Fin (d + 1), flatCoordLoadT bspec rfl b x c) = ∑ r : Fin d, visBoxVal (V r) b := fun x b => by
    have hstar : spec.bareStarAt x.1.1 RWord.nil ∈ bspec.visStar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
    rcases hstar with ⟨C, V, hC, hadm, hst⟩
    refine ⟨C, V, hC, hadm, ?_⟩
    rw [hsum_coord b x, hst]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C))]
    · rw [Finset.sum_image (fun i _ j _ h => hC h)]
      exact Finset.sum_congr rfl fun r _ => by rw [mkFlatStar_apply _ hC V r]
    · intro c _ hc
      have hno : ∀ r, C r ≠ c := fun r hr => hc (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      rw [mkFlatStar_apply_not_mem _ C V hno]
  have hsum_unit : ∀ x : FullTree spec, (∑ c : spec.Col, spec.toColorGraph.unitLoad x c) = d :=
    fun x => spec.toColorGraph.sum_unitLoad_eq (flatThree_vis_regular hd (genVec d D0) (genVec d D1) (genVec d M)) x
  constructor
  · intro s k hk
    have hDs : d ∈ (if s = false then D0 else D1) := by cases s <;> simpa using ‹_›
    obtain ⟨q, coeff, hkeq⟩ := exists_genVec_decomp (by omega : 0 < d) hDs hk
    let idxOf : Fin d → ThreeIdx d d d := fun r => if s = false then Sum.inl r else Sum.inr (Sum.inl r)
    let ℓ : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
      q * spec.toColorGraph.unitLoad x c + ∑ r : Fin d, coeff r * flatCoordLoadT bspec rfl (idxOf r) x c
    rw [spec.toColorGraph.mem_clopenSide_iff_load]
    refine ⟨ℓ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact validLoad_add
        ⟨fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.off x c h, mul_zero],
         fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.symm x c h]⟩
        (validLoad_sum Finset.univ _ fun r _ =>
          ⟨fun x c h => by rw [(flatCoordLoadT_valid bspec rfl _).off x c h, mul_zero],
           fun x c h => by rw [(flatCoordLoadT_valid bspec rfl _).symm x c h]⟩)
    · intro x hx
      refine le_of_eq ?_; symm
      simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_unit x, hkeq]
      rw [Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨_, V, _, hadm, hsr⟩ := hsum_star x (idxOf r)
      rw [hsr]
      have hxs : (x.1.1 RWord.nil).2.1 = s := hx
      rw [hxs] at hadm
      cases s
      · simp only [idxOf, ↓reduceIte]; rw [hadm.2.1 r]
      · simp only [idxOf, Bool.true_eq_false, ↓reduceIte]; rw [hadm.2.2 r]
    · intro x hx
      simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_unit x, hkeq]
      rw [Finset.sum_comm]; gcongr with r _
      rw [← Finset.mul_sum]
      obtain ⟨_, V, _, hadm, hsr⟩ := hsum_star x (idxOf r)
      rw [hsr]
      have hxs : (x.1.1 RWord.nil).2.1 = !s := hx
      rw [hxs] at hadm
      cases s
      · simp only [idxOf, ↓reduceIte]; exact Nat.mul_le_mul_left _ (hadm.2.1 r)
      · simp only [idxOf, Bool.true_eq_false, ↓reduceIte]; exact Nat.mul_le_mul_left _ (hadm.2.2 r)
    · exact locallyConstant_add_load
        (spec.toColorGraph.locallyConstant_unitLoad.comp fun f c => q * f c)
        (locallyConstant_sum_load Finset.univ _ fun r _ =>
          (flatCoordLoadT_lc bspec rfl (idxOf r)).comp fun f c => coeff r * f c)
  · intro k hk
    obtain ⟨q, coeff, hkeq⟩ := exists_genVec_decomp (by omega : 0 < d) hdM hk
    let ℓ : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
      q * spec.toColorGraph.unitLoad x c + ∑ r : Fin d, coeff r * flatCoordLoadT bspec rfl (Sum.inr (Sum.inr r)) x c
    rw [spec.toColorGraph.mem_clopenPerfect_iff_load]
    refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
    · exact validLoad_add
        ⟨fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.off x c h, mul_zero],
         fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.symm x c h]⟩
        (validLoad_sum Finset.univ _ fun r _ =>
          ⟨fun x c h => by rw [(flatCoordLoadT_valid bspec rfl _).off x c h, mul_zero],
           fun x c h => by rw [(flatCoordLoadT_valid bspec rfl _).symm x c h]⟩)
    · intro x
      simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_unit x, hkeq]
      rw [Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨_, V, _, hadm, hsr⟩ := hsum_star x (Sum.inr (Sum.inr r))
      rw [hsr, hadm.1 r]
    · exact locallyConstant_add_load
        (spec.toColorGraph.locallyConstant_unitLoad.comp fun f c => q * f c)
        (locallyConstant_sum_load Finset.univ _ fun r _ =>
          (flatCoordLoadT_lc bspec rfl (Sum.inr (Sum.inr r))).comp fun f c => coeff r * f c)

theorem flatThree_pos_U {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {D0 D1 M : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (hdM : d ∈ M) :
    let spec := (flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).kTreeSpec
    (∀ s k, k ∈ (if s = false then D0 else D1) → k ∈ spec.toColorGraph.clopenSide s) ∧
    (∀ k, k ∈ M → k ∈ spec.toColorGraph.clopenPerfect) := by
  intro spec
  let bspec := flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)
  have hsum_coord : ∀ (b : ThreeIdx d d d) (x : FullTree spec),
      (∑ c : Fin (d + 1), flatCoordLoadU bspec rfl b x c) =
        ∑ c : Fin (d + 1), match (bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)).2 c with
          | Sum.inl () => 0 | Sum.inr (_, v) => visBoxVal v b := fun b x => by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hne_c : (RWord.nil : RWord (Fin (d + 1))).neighbor c = RWord.single c := RWord.neighbor_nil c
    have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    by_cases h : (x.1.1 (RWord.single c)).1 = true
    · simp only [flatCoordLoadU, projStar, bareStarAt, hne_c, hew, h, ↓reduceIte]; rfl
    · simp [flatCoordLoadU, projStar, bareStarAt, h]
  have hsum_star : ∀ (x : FullTree spec) (b : ThreeIdx d d d),
      ∃ (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeBox (genVec d D0) (genVec d D1) (genVec d M)),
        Function.Injective C ∧ VisAdmissible (genVec d D0) (genVec d D1) (genVec d M) (x.1.1 RWord.nil).2.1 (fun r => visBoxVal (V r)) ∧
      (∑ c : Fin (d + 1), flatCoordLoadU bspec rfl b x c) = ∑ r : Fin d, visBoxVal (V r) b := fun x b => by
    have hstar : bspec.projStar (spec.bareStarAt x.1.1 RWord.nil) ∈ bspec.visStar :=
      (x.2.1.2.2.2.2 RWord.nil x.2.1.1).1
    rcases hstar with ⟨C, V, hC, hadm, hst⟩
    refine ⟨C, V, hC, hadm, ?_⟩
    rw [hsum_coord b x, hst]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C))]
    · rw [Finset.sum_image (fun i _ j _ h => hC h)]
      exact Finset.sum_congr rfl fun r _ => by rw [mkFlatStar_apply _ hC V r]
    · intro c _ hc
      have hno : ∀ r, C r ≠ c := fun r hr => hc (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      rw [mkFlatStar_apply_not_mem _ C V hno]
  have hsum_unit : ∀ x : FullTree spec, (∑ c : spec.Col, spec.toColorGraph.unitLoad x c) = d :=
    fun x => spec.toColorGraph.sum_unitLoad_eq (flatThree_k_regular hd (genVec d D0) (genVec d D1) (genVec d M)) x
  constructor
  · intro s k hk
    have hDs : d ∈ (if s = false then D0 else D1) := by cases s <;> simpa using ‹_›
    obtain ⟨q, coeff, hkeq⟩ := exists_genVec_decomp (by omega : 0 < d) hDs hk
    let idxOf : Fin d → ThreeIdx d d d := fun r => if s = false then Sum.inl r else Sum.inr (Sum.inl r)
    let ℓ : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
      q * spec.toColorGraph.unitLoad x c + ∑ r : Fin d, coeff r * flatCoordLoadU bspec rfl (idxOf r) x c
    rw [spec.toColorGraph.mem_clopenSide_iff_load]
    refine ⟨ℓ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact validLoad_add
        ⟨fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.off x c h, mul_zero],
         fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.symm x c h]⟩
        (validLoad_sum Finset.univ _ fun r _ =>
          ⟨fun x c h => by rw [(flatCoordLoadU_valid bspec rfl _).off x c h, mul_zero],
           fun x c h => by rw [(flatCoordLoadU_valid bspec rfl _).symm x c h]⟩)
    · intro x hx
      refine le_of_eq ?_; symm
      simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_unit x, hkeq]
      rw [Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨_, V, _, hadm, hsr⟩ := hsum_star x (idxOf r)
      rw [hsr]
      have hxs : (x.1.1 RWord.nil).2.1 = s := hx
      rw [hxs] at hadm
      cases s
      · simp only [idxOf, ↓reduceIte]; rw [hadm.2.1 r]
      · simp only [idxOf, Bool.true_eq_false, ↓reduceIte]; rw [hadm.2.2 r]
    · intro x hx
      simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_unit x, hkeq]
      rw [Finset.sum_comm]; gcongr with r _
      rw [← Finset.mul_sum]
      obtain ⟨_, V, _, hadm, hsr⟩ := hsum_star x (idxOf r)
      rw [hsr]
      have hxs : (x.1.1 RWord.nil).2.1 = !s := hx
      rw [hxs] at hadm
      cases s
      · simp only [idxOf, ↓reduceIte]; exact Nat.mul_le_mul_left _ (hadm.2.1 r)
      · simp only [idxOf, Bool.true_eq_false, ↓reduceIte]; exact Nat.mul_le_mul_left _ (hadm.2.2 r)
    · exact locallyConstant_add_load
        (spec.toColorGraph.locallyConstant_unitLoad.comp fun f c => q * f c)
        (locallyConstant_sum_load Finset.univ _ fun r _ =>
          (flatCoordLoadU_lc bspec rfl (idxOf r)).comp fun f c => coeff r * f c)
  · intro k hk
    obtain ⟨q, coeff, hkeq⟩ := exists_genVec_decomp (by omega : 0 < d) hdM hk
    let ℓ : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
      q * spec.toColorGraph.unitLoad x c + ∑ r : Fin d, coeff r * flatCoordLoadU bspec rfl (Sum.inr (Sum.inr r)) x c
    rw [spec.toColorGraph.mem_clopenPerfect_iff_load]
    refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
    · exact validLoad_add
        ⟨fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.off x c h, mul_zero],
         fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.symm x c h]⟩
        (validLoad_sum Finset.univ _ fun r _ =>
          ⟨fun x c h => by rw [(flatCoordLoadU_valid bspec rfl _).off x c h, mul_zero],
           fun x c h => by rw [(flatCoordLoadU_valid bspec rfl _).symm x c h]⟩)
    · intro x
      simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_unit x, hkeq]
      rw [Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨_, V, _, hadm, hsr⟩ := hsum_star x (Sum.inr (Sum.inr r))
      rw [hsr, hadm.1 r]
    · exact locallyConstant_add_load
        (spec.toColorGraph.locallyConstant_unitLoad.comp fun f c => q * f c)
        (locallyConstant_sum_load Finset.univ _ fun r _ =>
          (flatCoordLoadU_lc bspec rfl (Sum.inr (Sum.inr r))).comp fun f c => coeff r * f c)

/-- Helper: build an allowed cyclic star of `(flatThreeBlockSpec d hd a0 a1 g).cyclicTreeSpec N`
centered at `sideVal : Bool` with injective colors `C`, visible boxes `V`, cyclic block `t + π r`. -/
def mkFlatThreeCyclicStar {d p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) (N : ℕ) (sideVal : Bool)
    (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeBox a0 a1 g)
    (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)) :
    ((flatThreeBlockSpec d hd a0 a1 g).cyclicTreeSpec N).StarData :=
  (sideVal, fun c =>
    if h : ∃ r : Fin d, C r = c then
      Sum.inr (!sideVal, (V (Classical.choose h), t + ((π (Classical.choose h)).1 : ZMod (2 * N + 1))))
    else Sum.inl ())

theorem mkFlatThreeCyclicStar_mem {d p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d)
    (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) (N : ℕ) (sideVal : Bool)
    {C : Fin d → Fin (d + 1)} (hC : Function.Injective C)
    (V : Fin d → ThreeBox a0 a1 g)
    (hadm : VisAdmissible a0 a1 g sideVal (fun r => visBoxVal (V r)))
    (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)) :
    mkFlatThreeCyclicStar hd a0 a1 g N sideVal C V t π ∈
      ((flatThreeBlockSpec d hd a0 a1 g).cyclicTreeSpec N).allowedStar := by
  let bspec := flatThreeBlockSpec d hd a0 a1 g
  refine ⟨⟨C, V, hC, hadm, ?_⟩, t, fun c => if h : ∃ r : Fin d, C r = c then π (Classical.choose h) else ⟨0, by omega⟩, ?_, ?_⟩
  · refine Prod.ext rfl (funext fun c => ?_)
    simp only [projStar, mkFlatThreeCyclicStar, mkFlatStar]
    split_ifs <;> rfl
  · intro c₁ c₂ h1 h2 hne
    have he1 : ∃ r : Fin d, C r = c₁ := by by_contra hf; simp [mkFlatThreeCyclicStar, hf] at h1
    have he2 : ∃ r : Fin d, C r = c₂ := by by_contra hf; simp [mkFlatThreeCyclicStar, hf] at h2
    simp only [dite_eq_left he1, dite_eq_left he2]
    intro heq
    have := π.injective heq
    exact hne ((Classical.choose_spec he1).symm.trans ((congrArg C this).trans (Classical.choose_spec he2)))
  · intro c t' vis m hm
    simp only [mkFlatThreeCyclicStar] at hm
    split_ifs at hm with h
    have h2 := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).2
    dsimp only; rw [← h2, dite_eq_left h]


end Theorem8Section
end InvariantProb
end Paper3
