import Paper3.InvProbBridge

/-!
# Paper 3, §9.2: Single-block full-list tree specs, cyclic exclusion, and unmarked full support
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace InvariantProb

open TreeSpec BlockTreeSpec PartialForests TreeMarkov Charges TableAlgebra Theorem1

section Corollary9Section

@[reducible] def flatFullBlockSpec (d : ℕ) [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) : BlockTreeSpec d where
  Col := Fin (d + 1)
  VType := Bool
  side := id
  Vis := GBox g
  visStar := {st | ∃ (C : Fin d → Fin (d + 1)) (V : Fin d → GBox g),
    Function.Injective C ∧ (∑ r : Fin d, visBoxVal (V r)) = g ∧ st = mkFlatStar st.1 C V}
  nonempty_visStar := by
    let C : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
    let V : Fin d → GBox g := pairFullVecBox hd (visBoxZero g)
    exact ⟨mkFlatStar false C V, C, V, fun i j h => Fin.ext (by simpa [C] using Fin.ext_iff.mp h),
      sum_pairFullVecBox hd (visBoxZero g), rfl⟩
  visStar_bipartite := by
    rintro ⟨s0, f0⟩ ⟨C, V, _, _, hst⟩ c t' v hm
    have hf0 : f0 = (mkFlatStar s0 C V).2 := congrArg Prod.snd hst
    rw [hf0] at hm; dsimp only [mkFlatStar] at hm; split_ifs at hm; exact (Prod.mk.inj (Sum.inr.inj hm)).1.symm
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
    refine ⟨mkFlatStar t' C' V', ⟨C', V', hC', sum_pairFullVecBox hd v, rfl⟩, rfl, ?_⟩
    have hc0 : C' ⟨0, by omega⟩ = c := by simp [C', placeFirst]
    rw [← hc0, mkFlatStar_apply t' hC' V' ⟨0, by omega⟩]
    have hV0 : V' ⟨0, by omega⟩ = v := by simp [V', pairFullVecBox]
    rw [hV0, ht', Bool.not_not]

theorem flatFull_deg {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) :
    ∀ st ∈ (flatFullBlockSpec d hd g).visStar,
      (Finset.univ.filter fun c => (st.2 c).isRight).card = d := by
  rintro ⟨s0, f0⟩ ⟨C, V, hC, _, hst⟩
  have hf0 : f0 = (mkFlatStar s0 C V).2 := congrArg Prod.snd hst
  change (Finset.univ.filter fun c => (f0 c).isRight).card = d
  rw [hf0]; exact mkFlatStar_active_card _ hC V

theorem flatFull_vis_regular {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) :
    (flatFullBlockSpec d hd g).visTreeSpec.toColorGraph.Regular d :=
  (flatFullBlockSpec d hd g).visTreeSpec.regular_toColorGraph (flatFull_deg hd g)

theorem flatFull_k_regular {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) :
    (flatFullBlockSpec d hd g).kTreeSpec.toColorGraph.Regular d :=
  (flatFullBlockSpec d hd g).kTreeSpec.regular_toColorGraph (by
    rintro st ⟨hvis, _⟩
    have hEq : (Finset.univ.filter fun c => (st.2 c).isRight) =
        Finset.univ.filter fun c => (((flatFullBlockSpec d hd g).projStar st).2 c).isRight := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [projStar]
      cases st.2 c with | inl u => cases u; rfl | inr p => rfl
    rw [hEq]; exact flatFull_deg hd g _ hvis)

theorem flatFull_pos_T {d : ℕ} [NeZero d] (hd : 3 ≤ d) {D : AddSubmonoid ℕ} (hdD : d ∈ D) :
    ∀ k ∈ D, k ∈ (flatFullBlockSpec d hd (genVec d D)).visTreeSpec.toColorGraph.clopenPerfect := by
  let bspec := flatFullBlockSpec d hd (genVec d D)
  let spec := bspec.visTreeSpec
  intro k hk
  obtain ⟨q, coeff, hkeq⟩ := exists_genVec_decomp (by omega : 0 < d) hdD hk
  let ℓ : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
    q * spec.toColorGraph.unitLoad x c + ∑ r : Fin d, coeff r * flatCoordLoadT bspec rfl r x c
  rw [spec.toColorGraph.mem_clopenPerfect_iff_load]
  refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
  · exact validLoad_add
      ⟨fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.off x c h, mul_zero],
       fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.symm x c h]⟩
      (validLoad_sum Finset.univ _ fun r _ =>
        ⟨fun x c h => by rw [(flatCoordLoadT_valid bspec rfl r).off x c h, mul_zero],
         fun x c h => by rw [(flatCoordLoadT_valid bspec rfl r).symm x c h]⟩)
  · intro x
    have hsum_u : ∑ c : spec.Col, spec.toColorGraph.unitLoad x c = d :=
      spec.toColorGraph.sum_unitLoad_eq (flatFull_vis_regular hd (genVec d D)) x
    have hstar : spec.bareStarAt x.1.1 RWord.nil ∈ bspec.visStar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
    rcases hstar with ⟨C, V, hC, hVsum, hst⟩
    simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, hkeq]
    rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    have hcr : (∑ c : Fin (d + 1), flatCoordLoadT bspec rfl r x c) = genVec d D r := by
      have h1 : (∑ c : Fin (d + 1), flatCoordLoadT bspec rfl r x c) =
          ∑ c : Fin (d + 1), Sum.elim (fun _ => 0) (fun p : Bool × GBox (genVec d D) => visBoxVal p.2 r)
            ((spec.bareStarAt x.1.1 RWord.nil).2 c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hne_c : (RWord.nil : RWord (Fin (d + 1))).neighbor c = RWord.single c := RWord.neighbor_nil c
        have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
          unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
        by_cases h : (x.1.1 (RWord.single c)).1 = true
        · simp only [flatCoordLoadT, bareStarAt, hne_c, hew, h, ↓reduceIte, Sum.elim_inr]; rfl
        · simp [flatCoordLoadT, bareStarAt, h]
      rw [h1, hst, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C))]
      · rw [Finset.sum_image (fun i _ j _ h => hC h)]
        have hvr : (∑ j : Fin d, visBoxVal (V j) r) = genVec d D r := by
          simpa [Finset.sum_apply] using congrFun hVsum r
        rw [← hvr]
        exact Finset.sum_congr rfl fun j _ => by rw [mkFlatStar_apply _ hC V j, Sum.elim_inr]
      · intro c _ hc
        have hno : ∀ j, C j ≠ c := fun j hj => hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
        rw [mkFlatStar_apply_not_mem _ C V hno, Sum.elim_inl]
    rw [hcr]
  · exact locallyConstant_add_load
      (spec.toColorGraph.locallyConstant_unitLoad.comp fun f c => q * f c)
      (locallyConstant_sum_load Finset.univ _ fun r _ =>
        (flatCoordLoadT_lc bspec rfl r).comp fun f c => coeff r * f c)

theorem flatFull_pos_U {d : ℕ} [NeZero d] (hd : 3 ≤ d) {D : AddSubmonoid ℕ} (hdD : d ∈ D) :
    ∀ k ∈ D, k ∈ (flatFullBlockSpec d hd (genVec d D)).kTreeSpec.toColorGraph.clopenPerfect := by
  let bspec := flatFullBlockSpec d hd (genVec d D)
  let spec := bspec.kTreeSpec
  intro k hk
  obtain ⟨q, coeff, hkeq⟩ := exists_genVec_decomp (by omega : 0 < d) hdD hk
  let ℓ : FullTree spec → Fin (d + 1) → ℕ := fun x c =>
    q * spec.toColorGraph.unitLoad x c + ∑ r : Fin d, coeff r * flatCoordLoadU bspec rfl r x c
  rw [spec.toColorGraph.mem_clopenPerfect_iff_load]
  refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
  · exact validLoad_add
      ⟨fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.off x c h, mul_zero],
       fun x c h => by rw [spec.toColorGraph.validLoad_unitLoad.symm x c h]⟩
      (validLoad_sum Finset.univ _ fun r _ =>
        ⟨fun x c h => by rw [(flatCoordLoadU_valid bspec rfl r).off x c h, mul_zero],
         fun x c h => by rw [(flatCoordLoadU_valid bspec rfl r).symm x c h]⟩)
  · intro x
    have hsum_u : ∑ c : spec.Col, spec.toColorGraph.unitLoad x c = d :=
      spec.toColorGraph.sum_unitLoad_eq (flatFull_k_regular hd (genVec d D)) x
    have hstar : bspec.projStar (spec.bareStarAt x.1.1 RWord.nil) ∈ bspec.visStar :=
      (x.2.1.2.2.2.2 RWord.nil x.2.1.1).1
    rcases hstar with ⟨C, V, hC, hVsum, hst⟩
    simp only [ℓ, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, hkeq]
    rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    have hcr : (∑ c : Fin (d + 1), flatCoordLoadU bspec rfl r x c) = genVec d D r := by
      have h1 : (∑ c : Fin (d + 1), flatCoordLoadU bspec rfl r x c) =
          ∑ c : Fin (d + 1), match (bspec.projStar (spec.bareStarAt x.1.1 RWord.nil)).2 c with
            | Sum.inl () => 0 | Sum.inr (_, v) => visBoxVal v r := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hne_c : (RWord.nil : RWord (Fin (d + 1))).neighbor c = RWord.single c := RWord.neighbor_nil c
        have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
          unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
        by_cases h : (x.1.1 (RWord.single c)).1 = true
        · simp only [flatCoordLoadU, projStar, bareStarAt, hne_c, hew, h, ↓reduceIte]; rfl
        · simp [flatCoordLoadU, projStar, bareStarAt, h]
      rw [h1, hst, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C))]
      · rw [Finset.sum_image (fun i _ j _ h => hC h)]
        have hvr : (∑ j : Fin d, visBoxVal (V j) r) = genVec d D r := by
          simpa [Finset.sum_apply] using congrFun hVsum r
        rw [← hvr]
        exact Finset.sum_congr rfl fun j _ => by rw [mkFlatStar_apply _ hC V j]
      · intro c _ hc
        have hno : ∀ j, C j ≠ c := fun j hj => hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
        rw [mkFlatStar_apply_not_mem _ C V hno]
    rw [hcr]
  · exact locallyConstant_add_load
      (spec.toColorGraph.locallyConstant_unitLoad.comp fun f c => q * f c)
      (locallyConstant_sum_load Finset.univ _ fun r _ =>
        (flatCoordLoadU_lc bspec rfl r).comp fun f c => coeff r * f c)

def mkFlatFullCyclicStar {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) (N : ℕ)
    (sideVal : Bool) (C : Fin d → Fin (d + 1)) (V : Fin d → GBox g)
    (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)) :
    ((flatFullBlockSpec d hd g).cyclicTreeSpec N).StarData :=
  (sideVal, fun c =>
    if h : ∃ r : Fin d, C r = c then
      Sum.inr (!sideVal, (V (Classical.choose h), t + ((π (Classical.choose h)).1 : ZMod (2 * N + 1))))
    else Sum.inl ())

theorem mkFlatFullCyclicStar_mem {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) (N : ℕ)
    (sideVal : Bool) {C : Fin d → Fin (d + 1)} (hC : Function.Injective C)
    (V : Fin d → GBox g) (hVsum : (∑ r : Fin d, visBoxVal (V r)) = g)
    (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)) :
    mkFlatFullCyclicStar hd g N sideVal C V t π ∈ ((flatFullBlockSpec d hd g).cyclicTreeSpec N).allowedStar := by
  refine ⟨⟨C, V, hC, hVsum, ?_⟩, t, fun c => if h : ∃ r : Fin d, C r = c then π (Classical.choose h) else ⟨0, by omega⟩, ?_, ?_⟩
  · refine Prod.ext rfl (funext fun c => ?_)
    simp only [projStar, mkFlatFullCyclicStar, mkFlatStar]; split_ifs <;> rfl
  · intro c₁ c₂ h1 h2 hne
    have he1 : ∃ r : Fin d, C r = c₁ := by by_contra hf; simp [mkFlatFullCyclicStar, hf] at h1
    have he2 : ∃ r : Fin d, C r = c₂ := by by_contra hf; simp [mkFlatFullCyclicStar, hf] at h2
    simp only [dite_eq_left he1, dite_eq_left he2]
    intro heq
    exact hne ((Classical.choose_spec he1).symm.trans ((congrArg C (π.injective heq)).trans (Classical.choose_spec he2)))
  · intro c t' vis m hm
    simp only [mkFlatFullCyclicStar] at hm; split_ifs at hm with h
    have h2 := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).2
    dsimp only; rw [← h2, dite_eq_left h]

/-- Unified §9.2 cyclic exclusion on `(flatFullBlockSpec d hd (genVec d D)).cyclicTreeSpec N`. -/
theorem flatFull_cyclic_excl {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {D : AddSubmonoid ℕ} (hdD : d ∈ D)
    (N : ℕ) (hcop : Nat.Coprime d (2 * N + 1)) (s : Bool) (k : ℕ)
    (ℓ : FullTree ((flatFullBlockSpec d hd (genVec d D)).cyclicTreeSpec N) → Fin (d + 1) → ℕ)
    [MeasurableSpace (FullTree ((flatFullBlockSpec d hd (genVec d D)).cyclicTreeSpec N))]
    [BorelSpace (FullTree ((flatFullBlockSpec d hd (genVec d D)).cyclicTreeSpec N))]
    (hvalid : ((flatFullBlockSpec d hd (genVec d D)).cyclicTreeSpec N).toColorGraph.ValidLoad ℓ)
    (hborel : IsBorelMap ℓ) (hle_k : ∀ x c, ℓ x c ≤ k)
    (hsrc : ∀ x, (x.1.1 RWord.nil).2.1 = s → k ≤ ∑ c : Fin (d + 1), ℓ x c)
    (htar : ∀ x, (x.1.1 RWord.nil).2.1 = !s → ∑ c : Fin (d + 1), ℓ x c ≤ k) :
    k ∈ D := by
  let g := genVec d D
  let spec := (flatFullBlockSpec d hd g).cyclicTreeSpec N
  obtain ⟨val, _, hlo, hhi⟩ := spec.lemmaA3_edge_games s k
    (fun _ => k) (fun _ => k) ℓ hvalid hborel hle_k hsrc htar
  have hex_kind : ∀ (c : Fin (d + 1)) (v : GBox g) (t : ZMod (2 * N + 1)),
      ∃ st ∈ spec.allowedStar, st.1 = s ∧ st.2 c = Sum.inr (!s, (v, t)) := fun c v t => by
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C := placeFirst (by omega : 1 ≤ d) c rest
    have hC := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    refine ⟨mkFlatFullCyclicStar hd g N s C (pairFullVecBox hd v) t (Equiv.refl _),
      mkFlatFullCyclicStar_mem hd g N s hC _ (sum_pairFullVecBox hd v) t (Equiv.refl _), rfl, ?_⟩
    have hc0 : C ⟨0, by omega⟩ = c := by simp [C, placeFirst]
    have hex : ∃ r : Fin d, C r = c := ⟨⟨0, by omega⟩, hc0⟩
    have hch : Classical.choose hex = ⟨0, by omega⟩ := hC ((Classical.choose_spec hex).trans hc0.symm)
    simp [mkFlatFullCyclicStar, dite_eq_left hex, hch, pairFullVecBox]
  have hval_congr : ∀ {k₁ k₂ : spec.EdgeKind s},
      k₁.col = k₂.col → k₁.src = k₂.src → k₁.tgt = k₂.tgt → k₁.mark = k₂.mark → val k₁ = val k₂ := by
    intro k₁ k₂ hc hs ht hm; cases k₁; cases k₂; dsimp only at *; subst hc hs ht hm; rfl
  let tab (c : Fin (d + 1)) (v : Fin d → ℕ) (t : ZMod (2 * N + 1)) : ℕ :=
    if hv : v ≤ g then
      val ⟨c, s, !s, (mkVisBox v hv, t), rfl, rfl, hex_kind c (mkVisBox v hv) t⟩
    else 0
  have hfull_eq : ∀ (C : Fin d → Fin (d + 1)) (V : Fin d → Fin d → ℕ) (t : ZMod (2 * N + 1))
      (π : Equiv.Perm (Fin d)), Function.Injective C → (∑ r : Fin d, V r) = g →
      ∑ r : Fin d, tab (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) = k := by
    intro C V t π hC hVsum
    have hVle : ∀ r, V r ≤ g := fun r b =>
      (Finset.single_le_sum (f := fun j => V j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans
        (by simpa [Finset.sum_apply] using (congrFun hVsum b).le)
    let Vb : Fin d → GBox g := fun r => mkVisBox (V r) (hVle r)
    have hVb_sum : (∑ r : Fin d, visBoxVal (Vb r)) = g := hVsum
    have hge : k ≤ ∑ r : Fin d, tab (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) := by
      let st := mkFlatFullCyclicStar hd g N s C Vb t π
      have h1 := hlo st (mkFlatFullCyclicStar_mem hd g N s hC Vb hVb_sum t π) rfl
      refine h1.trans (le_of_eq ?_)
      refine Finset.sum_bij (fun i _ => Classical.choose (show ∃ r : Fin d, C r = i.1 by
          by_contra hf; have hi := i.2; simp [st, mkFlatFullCyclicStar, hf] at hi))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ heq => by
          have h1' := Classical.choose_spec (show ∃ r : Fin d, C r = i₁.1 by
            by_contra hf; have hi := i₁.2; simp [st, mkFlatFullCyclicStar, hf] at hi)
          have h2' := Classical.choose_spec (show ∃ r : Fin d, C r = i₂.1 by
            by_contra hf; have hi := i₂.2; simp [st, mkFlatFullCyclicStar, hf] at hi)
          exact Subtype.ext (h1'.symm.trans ((congrArg C heq).trans h2')))
        (fun r _ => ⟨⟨C r, by
            have hex : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
            simp [st, mkFlatFullCyclicStar, hex]⟩,
          Finset.mem_univ _, hC (Classical.choose_spec (⟨r, rfl⟩ : ∃ j, C j = C r))⟩)
        (fun i _ => by
          have hex : ∃ r : Fin d, C r = i.1 := by
            by_contra hf; have hi := i.2; simp [st, mkFlatFullCyclicStar, hf] at hi
          set r := Classical.choose hex
          have hr : C r = i.1 := Classical.choose_spec hex
          have hsp := spec.starEnd_spec st i
          simp only [st, mkFlatFullCyclicStar, dite_eq_left hex] at hsp
          have hend : spec.starEnd st i = (!s, (Vb r, t + ((π r).1 : ZMod (2 * N + 1)))) := Sum.inr.inj hsp.symm
          simp only [tab, dite_eq_left (hVle r)]
          exact hval_congr hr.symm rfl (congrArg Prod.fst hend) (congrArg Prod.snd hend))
    have hle : (∑ r : Fin d, tab (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))) ≤ k := by
      let st := mkFlatFullCyclicStar hd g N (!s) C Vb t π
      have h1 := hhi st (mkFlatFullCyclicStar_mem hd g N (!s) hC Vb hVb_sum t π) rfl
      refine le_trans (le_of_eq ?_) h1
      symm
      refine Finset.sum_bij (fun i _ => Classical.choose (show ∃ r : Fin d, C r = i.1 by
          by_contra hf; have hi := i.2; simp [st, mkFlatFullCyclicStar, hf] at hi))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ heq => by
          have h1' := Classical.choose_spec (show ∃ r : Fin d, C r = i₁.1 by
            by_contra hf; have hi := i₁.2; simp [st, mkFlatFullCyclicStar, hf] at hi)
          have h2' := Classical.choose_spec (show ∃ r : Fin d, C r = i₂.1 by
            by_contra hf; have hi := i₂.2; simp [st, mkFlatFullCyclicStar, hf] at hi)
          exact Subtype.ext (h1'.symm.trans ((congrArg C heq).trans h2')))
        (fun r _ => ⟨⟨C r, by
            have hex : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
            simp [st, mkFlatFullCyclicStar, hex]⟩,
          Finset.mem_univ _, hC (Classical.choose_spec (⟨r, rfl⟩ : ∃ j, C j = C r))⟩)
        (fun i _ => by
          have hex : ∃ r : Fin d, C r = i.1 := by
            by_contra hf; have hi := i.2; simp [st, mkFlatFullCyclicStar, hf] at hi
          set r := Classical.choose hex
          have hr : C r = i.1 := Classical.choose_spec hex
          have hsp := spec.starEnd_spec st i
          simp only [st, mkFlatFullCyclicStar, dite_eq_left hex] at hsp
          have hend0 : spec.starEnd st i = (!!s, (Vb r, t + ((π r).1 : ZMod (2 * N + 1)))) := Sum.inr.inj hsp.symm
          have hend : spec.starEnd st i = (s, (Vb r, t + ((π r).1 : ZMod (2 * N + 1)))) := by rwa [Bool.not_not] at hend0
          simp only [tab, dite_eq_left (hVle r)]
          exact hval_congr hr.symm (congrArg Prod.fst hend) rfl (congrArg Prod.snd hend))
    exact le_antisymm hle hge
  have helim := elim_color_and_cycle hd hcop g tab hfull_eq
  let c0 : Fin (d + 1) := ⟨0, by omega⟩
  let Cstd : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
  have hCstd : Function.Injective Cstd := fun i j h => Fin.ext (by simpa [Cstd] using Fin.ext_iff.mp h)
  have hmem := monoid_of_exact_box (k := k) hd g (fun v => tab c0 v 0) (fun V hVsum => by
    have h1 := hfull_eq Cstd V 0 (Equiv.refl _) hCstd hVsum
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hle : V r ≤ g := fun b =>
      (Finset.single_le_sum (f := fun j => V j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans
        (by simpa [Finset.sum_apply] using (congrFun hVsum b).le)
    exact helim c0 (Cstd r) (V r) hle 0 _)
  rwa [closure_genVec_eq (by omega : 0 < d) hdD] at hmem

/-- Full-support invariant probability on the unmarked space `(flatFullBlockSpec d hd g).visTreeSpec`:
uniform distribution on ALL allowed stars (`Supp = Set.univ`)! -/
theorem flatFull_fullSupport_T {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) :
    (flatFullBlockSpec d hd g).visTreeSpec.toColorGraph.HasFullSupportInvariantProb := by
  let bspec := flatFullBlockSpec d hd g
  let spec := bspec.visTreeSpec
  let S : Finset spec.StarData := Finset.univ.filter (· ∈ spec.allowedStar)
  have hSne : S.Nonempty := by
    obtain ⟨st, hst⟩ := spec.nonempty_allowedStar
    exact ⟨st, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩⟩
  have hflip : ∀ st ∈ S, flipBoolStar st ∈ S := fun st hst => by
    rcases st with ⟨s0, f0⟩
    have hall : (s0, f0) ∈ bspec.visStar := (Finset.mem_filter.mp hst).2
    rcases hall with ⟨C, V, hC, hVsum, hstEq⟩
    rw [hstEq, flipBoolStar_mkFlatStar]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, V, hC, hVsum, rfl⟩
  let B : BalancedStars spec :=
    { stars := S
      nonempty := hSne
      allowed := fun s hs => (Finset.mem_filter.mp hs).2
      wStar := fun _ => (1 : ℚ) / (S.card : ℚ)
      wStar_pos := fun _ _ => div_pos one_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hSne))
      balanced := fun t₁ t₂ c e => by
        unfold slotMass
        refine Finset.sum_bij (fun s _ => flipBoolStar s) ?_
          (fun s₁ _ s₂ _ h => by have := congrArg flipBoolStar h; rwa [flipBoolStar_invol, flipBoolStar_invol] at this)
          ?_ (fun _ _ => rfl)
        · intro s hs
          simp only [Finset.mem_filter] at hs ⊢
          rcases hs with ⟨hsS, hs1, hsc⟩
          have ht2 : t₂ = !t₁ := by
            have hbp := spec.star_bipartite s (Finset.mem_filter.mp hsS).2 c t₂ e hsc
            change t₂ = !s.1 at hbp; rw [hs1] at hbp; exact hbp
          refine ⟨hflip s hsS, ?_, ?_⟩
          · dsimp only [flipBoolStar]; rw [hs1, ht2]
          · dsimp only [flipBoolStar]; rw [hsc]; dsimp only; rw [ht2, Bool.not_not]
        · intro s hs
          simp only [Finset.mem_filter] at hs
          rcases hs with ⟨hsS, hs1, hsc⟩
          have ht1 : t₁ = !t₂ := by
            have hbp := spec.star_bipartite s (Finset.mem_filter.mp hsS).2 c t₁ e hsc
            change t₁ = !s.1 at hbp; rw [hs1] at hbp; exact hbp
          refine ⟨flipBoolStar s, ?_, flipBoolStar_invol s⟩
          simp only [Finset.mem_filter]
          refine ⟨hflip s hsS, ?_, ?_⟩
          · dsimp only [flipBoolStar]; rw [hs1, ht1]
          · dsimp only [flipBoolStar]; rw [hsc]; dsimp only; rw [ht1, Bool.not_not] }
  have htot : (∑ s ∈ B.stars, B.wStar s) = 1 := by
    simp only [B, Finset.sum_const, nsmul_eq_mul]
    have hc : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'
    field_simp [hc]
  refine ⟨balancedStarsToInvariantProb B htot, fun U hU ⟨x, hxU⟩ =>
    balancedStarsToInvariantProb_pos B htot hU hxU (fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1.2.2.2.2 w hw⟩)⟩

/-- Finite `KMark d` subset bounded by `|z| ≤ N` (together with all `d` limit points). -/
def boundedKMarkFinset (d N : ℕ) : Finset (KMark d) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).image KMark.pt ∪ Finset.univ.image KMark.lim

theorem mem_boundedKMarkFinset {d N : ℕ} (km : KMark d) :
    km ∈ boundedKMarkFinset d N ↔ match km with | KMark.pt z => |z| ≤ (N : ℤ) | KMark.lim _ => True := by
  simp only [boundedKMarkFinset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and]
  cases km with
  | pt z =>
    constructor
    · rintro (⟨z', hz', hEq⟩ | ⟨_, h⟩)
      · injection hEq with hzz; subst hzz; exact abs_le.mpr hz'
      · cases h
    · intro hz; exact Or.inl ⟨z, abs_le.mp hz, rfl⟩
  | lim r =>
    simp


end Corollary9Section
end InvariantProb
end Paper3
