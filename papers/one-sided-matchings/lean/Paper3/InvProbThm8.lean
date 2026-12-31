import Paper3.InvProbFlatThree

/-!
# Paper 3, §9.1: Cyclic exclusion on flat three-block spaces and Theorem 8
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace InvariantProb

open TreeSpec BlockTreeSpec PartialForests TreeMarkov Charges TableAlgebra Assembly Theorem1

section Theorem8Section

/-- Unified §9.1 cyclic exclusion on `(flatThreeBlockSpec d hd a0 a1 g).cyclicTreeSpec N`
(with `Nat.Coprime d (2 * N + 1)`, covering BOTH `N = 0` for `T` and Lemma 5's `N > 0` for `U`!). -/
theorem flatThree_cyclic_excl {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {D0 D1 M : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (hdM : d ∈ M)
    (hm0 : M ≤ D0) (hm1 : M ≤ D1)
    (hcomp0 : ∀ x ∈ D0, (d - 1) * x ∈ D1) (hcomp1 : ∀ x ∈ D1, (d - 1) * x ∈ D0)
    (N : ℕ) (hcop : Nat.Coprime d (2 * N + 1)) (s : Bool) (k : ℕ)
    (ℓ : FullTree ((flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).cyclicTreeSpec N) → Fin (d + 1) → ℕ)
    [MeasurableSpace (FullTree ((flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).cyclicTreeSpec N))]
    [BorelSpace (FullTree ((flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).cyclicTreeSpec N))]
    (hvalid : ((flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).cyclicTreeSpec N).toColorGraph.ValidLoad ℓ)
    (hborel : IsBorelMap ℓ)
    (hle_k : ∀ x c, ℓ x c ≤ k)
    (hsrc : ∀ x, (x.1.1 RWord.nil).2.1 = s → k ≤ ∑ c : Fin (d + 1), ℓ x c)
    (htar : ∀ x, (x.1.1 RWord.nil).2.1 = !s → ∑ c : Fin (d + 1), ℓ x c ≤ k) :
    k ∈ (if s = false then D0 else D1) := by
  let a0 := genVec d D0; let a1 := genVec d D1; let g := genVec d M
  let spec := (flatThreeBlockSpec d hd a0 a1 g).cyclicTreeSpec N
  obtain ⟨val, _, hlo, hhi⟩ := spec.lemmaA3_edge_games s k
    (fun _ => k) (fun _ => k) ℓ hvalid hborel hle_k hsrc htar
  -- Define `tab c v t` by reading `val` on edge kind `(c, s, !s, (v, t))`.
  have hex_kind : ∀ (c : Fin (d + 1)) (v : ThreeBox a0 a1 g) (t : ZMod (2 * N + 1)),
      ∃ st ∈ spec.allowedStar, st.1 = s ∧ st.2 c = Sum.inr (!s, (v, t)) := fun c v t => by
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C := placeFirst (by omega : 1 ≤ d) c rest
    have hC := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    let V := pairFullVecBox hd v
    have hsum := sum_pairFullVecBox hd v
    have hadm : VisAdmissible a0 a1 g s (fun r => visBoxVal (V r)) := by
      refine ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inr i)), ?_⟩
      cases s
      · exact ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i),
               fun i => (show ∑ r : Fin d, visBoxVal (V r) (Sum.inr (Sum.inl i)) = a1 i by
                 simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))).le⟩
      · exact ⟨fun i => (show ∑ r : Fin d, visBoxVal (V r) (Sum.inl i) = a0 i by
                 simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i)).le,
               fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))⟩
    refine ⟨mkFlatThreeCyclicStar hd a0 a1 g N s C V t (Equiv.refl _),
      mkFlatThreeCyclicStar_mem hd a0 a1 g N s hC V hadm t (Equiv.refl _), rfl, ?_⟩
    have hc0 : C ⟨0, by omega⟩ = c := by simp [C, placeFirst]
    have hex : ∃ r : Fin d, C r = c := ⟨⟨0, by omega⟩, hc0⟩
    have hch : Classical.choose hex = ⟨0, by omega⟩ := hC ((Classical.choose_spec hex).trans hc0.symm)
    simp [mkFlatThreeCyclicStar, dite_eq_left hex, hch, V, pairFullVecBox]
  have hval_congr : ∀ {k₁ k₂ : spec.EdgeKind s},
      k₁.col = k₂.col → k₁.src = k₂.src → k₁.tgt = k₂.tgt → k₁.mark = k₂.mark → val k₁ = val k₂ := by
    intro k₁ k₂ hc hs ht hm; cases k₁; cases k₂; dsimp only at *; subst hc hs ht hm; rfl
  let tab (c : Fin (d + 1)) (v : ThreeIdx d d d → ℕ) (t : ZMod (2 * N + 1)) : ℕ :=
    if hv : v ≤ ThreeTotal a0 a1 g then
      val ⟨c, s, !s, (mkVisBox v hv, t), rfl, rfl, hex_kind c (mkVisBox v hv) t⟩
    else 0
  -- Helper: star sum on `mkFlatThreeCyclicStar sideVal C V t π` equals `∑ r, tab (C r) (visBoxVal (V r)) (t + π r)`!
  have hstar_sum_src : ∀ (C : Fin d → Fin (d + 1)) (hC : Function.Injective C)
      (V : Fin d → ThreeBox a0 a1 g) (hadm : VisAdmissible a0 a1 g s (fun r => visBoxVal (V r)))
      (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      k ≤ ∑ r : Fin d, tab (C r) (visBoxVal (V r)) (t + ((π r).1 : ZMod (2 * N + 1))) := by
    intro C hC V hadm t π
    let st := mkFlatThreeCyclicStar hd a0 a1 g N s C V t π
    have hst := mkFlatThreeCyclicStar_mem hd a0 a1 g N s hC V hadm t π
    have h1 := hlo st hst rfl
    refine h1.trans (le_of_eq ?_)
    refine Finset.sum_bij (fun i _ => Classical.choose (show ∃ r : Fin d, C r = i.1 by
        by_contra hf; have hi := i.2; simp [st, mkFlatThreeCyclicStar, hf] at hi))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ heq => by
        have h1' := Classical.choose_spec (show ∃ r : Fin d, C r = i₁.1 by
          by_contra hf; have hi := i₁.2; simp [st, mkFlatThreeCyclicStar, hf] at hi)
        have h2' := Classical.choose_spec (show ∃ r : Fin d, C r = i₂.1 by
          by_contra hf; have hi := i₂.2; simp [st, mkFlatThreeCyclicStar, hf] at hi)
        exact Subtype.ext (h1'.symm.trans ((congrArg C heq).trans h2')))
      (fun r _ => by
        have hact : (st.2 (C r)).isRight = true := by
          have hex : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
          simp [st, mkFlatThreeCyclicStar, hex]
        exact ⟨⟨C r, hact⟩, Finset.mem_univ _, hC (Classical.choose_spec (show ∃ j : Fin d, C j = C r from ⟨r, rfl⟩))⟩)
      (fun i _ => by
        have hex : ∃ r : Fin d, C r = i.1 := by
          by_contra hf; have hi := i.2; simp [st, mkFlatThreeCyclicStar, hf] at hi
        set r := Classical.choose hex
        have hr : C r = i.1 := Classical.choose_spec hex
        have hsp := spec.starEnd_spec st i
        simp only [st, mkFlatThreeCyclicStar, dite_eq_left hex] at hsp
        have hend : spec.starEnd st i = (!s, (V r, t + ((π r).1 : ZMod (2 * N + 1)))) := Sum.inr.inj hsp.symm
        simp only [tab, dite_eq_left (visBoxVal_le (V r))]
        have hmk : mkVisBox (visBoxVal (V r)) (visBoxVal_le (V r)) = V r := visBox_ext rfl
        exact hval_congr hr.symm rfl (congrArg Prod.fst hend) (by dsimp only; rw [congrArg Prod.snd hend, hmk]))
  have hstar_sum_tar : ∀ (C : Fin d → Fin (d + 1)) (hC : Function.Injective C)
      (V : Fin d → ThreeBox a0 a1 g) (hadm : VisAdmissible a0 a1 g (!s) (fun r => visBoxVal (V r)))
      (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      (∑ r : Fin d, tab (C r) (visBoxVal (V r)) (t + ((π r).1 : ZMod (2 * N + 1)))) ≤ k := by
    intro C hC V hadm t π
    let st := mkFlatThreeCyclicStar hd a0 a1 g N (!s) C V t π
    have hst := mkFlatThreeCyclicStar_mem hd a0 a1 g N (!s) hC V hadm t π
    have h1 := hhi st hst rfl
    refine le_trans (le_of_eq ?_) h1
    symm
    refine Finset.sum_bij (fun i _ => Classical.choose (show ∃ r : Fin d, C r = i.1 by
        by_contra hf; have hi := i.2; simp [st, mkFlatThreeCyclicStar, hf] at hi))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ heq => by
        have h1' := Classical.choose_spec (show ∃ r : Fin d, C r = i₁.1 by
          by_contra hf; have hi := i₁.2; simp [st, mkFlatThreeCyclicStar, hf] at hi)
        have h2' := Classical.choose_spec (show ∃ r : Fin d, C r = i₂.1 by
          by_contra hf; have hi := i₂.2; simp [st, mkFlatThreeCyclicStar, hf] at hi)
        exact Subtype.ext (h1'.symm.trans ((congrArg C heq).trans h2')))
      (fun r _ => by
        have hact : (st.2 (C r)).isRight = true := by
          have hex : ∃ j : Fin d, C j = C r := ⟨r, rfl⟩
          simp [st, mkFlatThreeCyclicStar, hex]
        exact ⟨⟨C r, hact⟩, Finset.mem_univ _, hC (Classical.choose_spec (show ∃ j : Fin d, C j = C r from ⟨r, rfl⟩))⟩)
      (fun i _ => by
        have hex : ∃ r : Fin d, C r = i.1 := by
          by_contra hf; have hi := i.2; simp [st, mkFlatThreeCyclicStar, hf] at hi
        set r := Classical.choose hex
        have hr : C r = i.1 := Classical.choose_spec hex
        have hsp := spec.starEnd_spec st i
        simp only [st, mkFlatThreeCyclicStar, dite_eq_left hex] at hsp
        have hend0 : spec.starEnd st i = (!!s, (V r, t + ((π r).1 : ZMod (2 * N + 1)))) := Sum.inr.inj hsp.symm
        have hend : spec.starEnd st i = (s, (V r, t + ((π r).1 : ZMod (2 * N + 1)))) := by rwa [Bool.not_not] at hend0
        simp only [tab, dite_eq_left (visBoxVal_le (V r))]
        have hmk : mkVisBox (visBoxVal (V r)) (visBoxVal_le (V r)) = V r := visBox_ext rfl
        exact hval_congr hr.symm (congrArg Prod.fst hend) rfl (by dsimp only; rw [congrArg Prod.snd hend, hmk]))
  -- Every full list occurs on BOTH sides → exact sum `= k`!
  have hfull_eq : ∀ (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeIdx d d d → ℕ) (t : ZMod (2 * N + 1))
      (π : Equiv.Perm (Fin d)), Function.Injective C → (∑ r : Fin d, V r) = ThreeTotal a0 a1 g →
      ∑ r : Fin d, tab (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) = k := by
    intro C V t π hC hVsum
    have hVle : ∀ r, V r ≤ ThreeTotal a0 a1 g := fun r b => by
      have h1 := congrFun hVsum b; simp only [Finset.sum_apply] at h1
      exact (Finset.single_le_sum (f := fun j => V j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans h1.le
    let Vb : Fin d → ThreeBox a0 a1 g := fun r => mkVisBox (V r) (hVle r)
    have hadm_all : ∀ sideVal, VisAdmissible a0 a1 g sideVal (fun r => visBoxVal (Vb r)) := fun sideVal => by
      refine ⟨fun i => by simpa [Vb, Finset.sum_apply, visTotal] using congrFun hVsum (Sum.inr (Sum.inr i)), ?_⟩
      cases sideVal
      · exact ⟨fun i => by simpa [Vb, Finset.sum_apply, visTotal] using congrFun hVsum (Sum.inl i),
               fun i => (show ∑ r : Fin d, visBoxVal (Vb r) (Sum.inr (Sum.inl i)) = a1 i by
                 simpa [Vb, Finset.sum_apply, visTotal] using congrFun hVsum (Sum.inr (Sum.inl i))).le⟩
      · exact ⟨fun i => (show ∑ r : Fin d, visBoxVal (Vb r) (Sum.inl i) = a0 i by
                 simpa [Vb, Finset.sum_apply, visTotal] using congrFun hVsum (Sum.inl i)).le,
               fun i => by simpa [Vb, Finset.sum_apply, visTotal] using congrFun hVsum (Sum.inr (Sum.inl i))⟩
    have hge := hstar_sum_src C hC Vb (hadm_all s) t π
    have hle := hstar_sum_tar C hC Vb (hadm_all (!s)) t π
    simpa [Vb] using le_antisymm hle hge
  -- Eliminate color and cyclic mark via `TableAlgebra.elim_color_and_cycle`!
  have helim := elim_color_and_cycle hd hcop (ThreeTotal a0 a1 g) tab hfull_eq
  let c0 : Fin (d + 1) := ⟨0, by omega⟩
  let f (v : ThreeIdx d d d → ℕ) : ℕ := tab c0 v 0
  let Cstd : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
  have hCstd : Function.Injective Cstd := fun i j h => Fin.ext (by simpa [Cstd] using Fin.ext_iff.mp h)
  have hle_of_adm : ∀ sideVal (V : Fin d → ThreeIdx d d d → ℕ),
      VisAdmissible a0 a1 g sideVal V → ∀ r, V r ≤ ThreeTotal a0 a1 g := fun sideVal V hadm r b => by
    have h1 : V r b ≤ ∑ j : Fin d, V j b :=
      Finset.single_le_sum (f := fun j => V j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    rcases b with i | i | i
    · cases sideVal
      · exact h1.trans (hadm.2.1 i).le
      · exact h1.trans (hadm.2.1 i)
    · cases sideVal
      · exact h1.trans (hadm.2.2 i)
      · exact h1.trans (hadm.2.2 i).le
    · exact h1.trans (hadm.1 i).le
  exact mem_side_monoid_of_box hd s hd0 hd1
    (fun i => genVec_mem hd0 i) (fun i => genVec_mem hd1 i)
    (fun i => hm0 (genVec_mem hdM i)) (fun i => hm1 (genVec_mem hdM i))
    hcomp0 hcomp1 f
    (fun V hVsum => by
      have h1 := hfull_eq Cstd V 0 (Equiv.refl _) hCstd hVsum
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hle : V r ≤ ThreeTotal a0 a1 g := fun b =>
        (Finset.single_le_sum (f := fun j => V j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans
          (by simpa [Finset.sum_apply] using (congrFun hVsum b).le)
      exact helim c0 (Cstd r) (V r) hle 0 _)
    (fun V hadm => by
      let Vb : Fin d → ThreeBox a0 a1 g := fun r => mkVisBox (V r) (hle_of_adm s V hadm r)
      have h1 := hstar_sum_src Cstd hCstd Vb (by simpa [Vb] using hadm) 0 (Equiv.refl _)
      refine h1.trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      exact helim (Cstd r) c0 (V r) (hle_of_adm s V hadm r) _ 0)

theorem flatThree_borelSide_subset_T {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {D0 D1 M : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (hdM : d ∈ M)
    (hm0 : M ≤ D0) (hm1 : M ≤ D1)
    (hcomp0 : ∀ x ∈ D0, (d - 1) * x ∈ D1) (hcomp1 : ∀ x ∈ D1, (d - 1) * x ∈ D0)
    [MeasurableSpace (FullTree (flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).visTreeSpec)]
    [BorelSpace (FullTree (flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).visTreeSpec)]
    (s : Bool) {k : ℕ}
    (hk : k ∈ (flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).visTreeSpec.toColorGraph.borelSide s) :
    k ∈ (if s = false then D0 else D1) := by
  let bspec := flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)
  let G := bspec.visTreeSpec.toColorGraph
  rw [G.mem_borelSide_iff_load] at hk
  obtain ⟨ℓ, hcov, hborel⟩ := hk
  let ℓt := G.trimLoad s k ℓ
  have hvalid_t := G.trimLoad_valid s k hcov.toValidLoad
  have hborel_t := G.trimLoad_borel s k hborel
  let : MeasurableSpace (FullTree (bspec.cyclicTreeSpec 0)) := borel _
  have : BorelSpace (FullTree (bspec.cyclicTreeSpec 0)) := ⟨rfl⟩
  let ℓ' : FullTree (bspec.cyclicTreeSpec 0) → Fin (d + 1) → ℕ := fun x c => ℓt (bspec.forgetZMod1 x) c
  have hvalid' : (bspec.cyclicTreeSpec 0).toColorGraph.ValidLoad ℓ' :=
    ⟨fun x c hnot => hvalid_t.off _ c hnot,
     fun x c hact => by
       change ℓt (bspec.forgetZMod1 ((bspec.cyclicTreeSpec 0).fullTurn c x)) c = _
       rw [bspec.forgetZMod1_turn c x]
       exact hvalid_t.symm _ c hact⟩
  have hborel' : IsBorelMap ℓ' := fun f => bspec.continuous_forgetZMod1.measurable (hborel_t f)
  have hle_k : ∀ x c, ℓ' x c ≤ k := fun x c =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
      (G.trimLoad_sum_le hcov (bspec.forgetZMod1 x))
  exact flatThree_cyclic_excl hd hd0 hd1 hdM hm0 hm1 hcomp0 hcomp1 0 (Nat.coprime_one_right d) s k
    ℓ' hvalid' hborel' hle_k
    (fun x hx => (G.trimLoad_source_eq hcov (x := bspec.forgetZMod1 x) hx).ge)
    (fun x hx => G.trimLoad_target_le hcov (x := bspec.forgetZMod1 x) hx)

theorem flatThree_clopenSide_subset_U {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {D0 D1 M : AddSubmonoid ℕ} (hd0 : d ∈ D0) (hd1 : d ∈ D1) (hdM : d ∈ M)
    (hm0 : M ≤ D0) (hm1 : M ≤ D1)
    (hcomp0 : ∀ x ∈ D0, (d - 1) * x ∈ D1) (hcomp1 : ∀ x ∈ D1, (d - 1) * x ∈ D0)
    (s : Bool) {k : ℕ}
    (hk : k ∈ (flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)).kTreeSpec.toColorGraph.clopenSide s) :
    k ∈ (if s = false then D0 else D1) := by
  let bspec := flatThreeBlockSpec d hd (genVec d D0) (genVec d D1) (genVec d M)
  let G := bspec.kTreeSpec.toColorGraph
  rw [G.mem_clopenSide_iff_load] at hk
  obtain ⟨ℓ, hcov, hlc⟩ := hk
  let ℓt := G.trimLoad s k ℓ
  have hvalid_t := G.trimLoad_valid s k hcov.toValidLoad
  have hlc_t := G.trimLoad_lc s k hlc
  have hle_k : ∀ x c, ℓt x c ≤ k := fun x c =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (G.trimLoad_sum_le hcov x)
  obtain ⟨N, _, hdvd, ℓ', hvalid', hlc', hle_k', hlo', hhi'⟩ :=
    bspec.lemma5_finite_observations s k (fun _ => k) (fun _ => k) ℓt hvalid_t hlc_t hle_k
      (fun x hx => (G.trimLoad_source_eq hcov hx).ge) (fun x hx => G.trimLoad_target_le hcov hx)
  let : MeasurableSpace (FullTree (bspec.cyclicTreeSpec N)) := borel _
  have : BorelSpace (FullTree (bspec.cyclicTreeSpec N)) := ⟨rfl⟩
  have hcop : Nat.Coprime d (2 * N + 1) := by
    obtain ⟨t, rfl⟩ := hdvd
    rw [show 2 * (d * t) + 1 = d * (2 * t) + 1 by ring]
    exact (Nat.coprime_mul_left_add_right d 1 (2 * t)).mpr (Nat.coprime_one_right d)
  exact flatThree_cyclic_excl hd hd0 hd1 hdM hm0 hm1 hcomp0 hcomp1 N hcop s k
    ℓ' hvalid' (IsBorelMap.of_lc hlc') hle_k' hlo' hhi'

/-- An invariant probability on `(flatThreeBlockSpec d hd a0 a1 g).visTreeSpec` (§9.1):
two symmetric full stars on the two sides with equal weight `1/2`. -/
theorem flatThree_hasInvariantProb_T {d : ℕ} [NeZero d] (hd : 3 ≤ d) (a0 a1 g : Fin d → ℕ) :
    (flatThreeBlockSpec d hd a0 a1 g).visTreeSpec.toColorGraph.HasInvariantProb := by
  let bspec := flatThreeBlockSpec d hd a0 a1 g
  let C0 : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
  have hC0 : Function.Injective C0 := fun i j h => Fin.ext (by simpa [C0] using Fin.ext_iff.mp h)
  let V0 : Fin d → ThreeBox a0 a1 g := pairFullVecBox hd (visBoxZero _)
  have hsum := sum_pairFullVecBox hd (visBoxZero (ThreeTotal a0 a1 g))
  have hadm : ∀ s : Bool, VisAdmissible a0 a1 g s (fun r => visBoxVal (V0 r)) := fun s => by
    refine ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inr i)), ?_⟩
    cases s
    · exact ⟨fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i),
             fun i => (show ∑ r : Fin d, visBoxVal (V0 r) (Sum.inr (Sum.inl i)) = a1 i by
               simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))).le⟩
    · exact ⟨fun i => (show ∑ r : Fin d, visBoxVal (V0 r) (Sum.inl i) = a0 i by
               simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inl i)).le,
             fun i => by simpa [Finset.sum_apply, visTotal] using congrFun hsum (Sum.inr (Sum.inl i))⟩
  let st0 : bspec.visTreeSpec.StarData := mkFlatStar false C0 V0
  let st1 : bspec.visTreeSpec.StarData := mkFlatStar true C0 V0
  have hne : st0 ≠ st1 := fun h => by have := congrArg Prod.fst h; simp [st0, st1, mkFlatStar] at this
  have hfl0 : flipBoolStar st0 = st1 := flipBoolStar_mkFlatStar false C0 V0
  have hfl1 : flipBoolStar st1 = st0 := flipBoolStar_mkFlatStar true C0 V0
  let B : BalancedStars bspec.visTreeSpec :=
    { stars := {st0, st1}
      nonempty := ⟨st0, Finset.mem_insert_self _ _⟩
      allowed := fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | h1
        · exact ⟨C0, V0, hC0, hadm false, rfl⟩
        · rw [Finset.mem_singleton.mp h1]; exact ⟨C0, V0, hC0, hadm true, rfl⟩
      wStar := fun _ => 1 / 2
      wStar_pos := fun _ _ => by norm_num
      balanced := fun t₁ t₂ c e => by
        unfold slotMass
        have hfl : ∀ s ∈ ({st0, st1} : Finset bspec.visTreeSpec.StarData), flipBoolStar s ∈ ({st0, st1} : Finset _) := by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | h1
          · rw [hfl0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · rw [Finset.mem_singleton.mp h1, hfl1]; exact Finset.mem_insert_self _ _
        refine Finset.sum_bij (fun s _ => flipBoolStar s) ?_
          (fun s₁ _ s₂ _ h => by have := congrArg flipBoolStar h; rwa [flipBoolStar_invol, flipBoolStar_invol] at this)
          ?_ (fun _ _ => rfl)
        · intro s hs
          simp only [Finset.mem_filter] at hs ⊢
          rcases hs with ⟨hsB, hs1, hsc⟩
          have ht2 : t₂ = !t₁ := by
            have hbp := bspec.visStar_bipartite s (by
              rcases Finset.mem_insert.mp hsB with rfl | h1
              · exact ⟨C0, V0, hC0, hadm false, rfl⟩
              · rw [Finset.mem_singleton.mp h1]; exact ⟨C0, V0, hC0, hadm true, rfl⟩) c t₂ e hsc
            change t₂ = !s.1 at hbp; rw [hs1] at hbp; exact hbp
          refine ⟨hfl s hsB, ?_, ?_⟩
          · dsimp only [flipBoolStar]; rw [hs1, ht2]
          · dsimp only [flipBoolStar]; rw [hsc]; dsimp only; rw [ht2, Bool.not_not]
        · intro s hs
          simp only [Finset.mem_filter] at hs
          rcases hs with ⟨hsB, hs1, hsc⟩
          have ht1 : t₁ = !t₂ := by
            have hbp := bspec.visStar_bipartite s (by
              rcases Finset.mem_insert.mp hsB with rfl | h1
              · exact ⟨C0, V0, hC0, hadm false, rfl⟩
              · rw [Finset.mem_singleton.mp h1]; exact ⟨C0, V0, hC0, hadm true, rfl⟩) c t₁ e hsc
            change t₁ = !s.1 at hbp; rw [hs1] at hbp; exact hbp
          refine ⟨flipBoolStar s, ?_, flipBoolStar_invol s⟩
          simp only [Finset.mem_filter]
          refine ⟨hfl s hsB, ?_, ?_⟩
          · dsimp only [flipBoolStar]; rw [hs1, ht1]
          · dsimp only [flipBoolStar]; rw [hsc]; dsimp only; rw [ht1, Bool.not_not] }
  have htot : (∑ s ∈ B.stars, B.wStar s) = 1 := by
    simp only [B, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]; norm_num
  exact ⟨balancedStarsToInvariantProb B htot⟩

/-- **Theorem 8 (sufficiency, §9.1)**: Realizes any weakly admissible five-tuple `(M, U₀, U₁, T₀, T₁)`
on a `d`-regular `(d + 1)`-colored Cantor forest with an invariant probability on clopens. -/
theorem theorem8_sufficient {d : ℕ} (hd : 3 ≤ d)
    {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFiveWeak d M U0 U1 T0 T1) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = (U0 : Set ℕ) ∧
      G.clopenSide true = (U1 : Set ℕ) ∧
      G.borelSide false = (T0 : Set ℕ) ∧
      G.borelSide true = (T1 : Set ℕ) ∧
      G.borelPerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) := by
  have : NeZero d := ⟨by omega⟩
  have hdU0 : d ∈ U0 := hadm.m_le_u0 hadm.d_mem
  have hdU1 : d ∈ U1 := hadm.m_le_u1 hadm.d_mem
  have hdT0 : d ∈ T0 := hadm.u0_le_t0 hdU0
  have hdT1 : d ∈ T1 := hadm.u1_le_t1 hdU1
  -- Space 1: level-free `T`-space with `(T₀, T₁, M)` and invariant probability `ν_T`.
  let bT := flatThreeBlockSpec d hd (genVec d T0) (genVec d T1) (genVec d M)
  let V_T := FullTree bT.visTreeSpec
  let : MeasurableSpace V_T := borel V_T
  have : BorelSpace V_T := ⟨rfl⟩
  let G_T := bT.visTreeSpec.toColorGraph
  -- Space 2: level-free `U`-space with `(U₀, U₁, M)` and `K`-marks.
  let bU := flatThreeBlockSpec d hd (genVec d U0) (genVec d U1) (genVec d M)
  let V_U := FullTree bU.kTreeSpec
  let : MeasurableSpace V_U := borel V_U
  have : BorelSpace V_U := ⟨rfl⟩
  let G_U := bU.kTreeSpec.toColorGraph
  -- Space 3: Theorem 1 forest for `(M, ⊤, ⊤, ⊤, ⊤)` giving `C = M` and all one-sided spectra `= ℕ`.
  have hadmTop : AdmissibleFive d M ⊤ ⊤ ⊤ ⊤ :=
    { u0_cofin := by simp [IsNumericalSemigroup]
      u1_cofin := by simp [IsNumericalSemigroup]
      t0_cofin := by simp [IsNumericalSemigroup]
      t1_cofin := by simp [IsNumericalSemigroup]
      d_mem := hadm.d_mem
      m_le_u0 := le_top
      m_le_u1 := le_top
      u0_le_t0 := le_top
      u1_le_t1 := le_top
      comp_u0 := fun _ _ => trivial
      comp_u1 := fun _ _ => trivial
      comp_t0 := fun _ _ => trivial
      comp_t1 := fun _ _ => trivial }
  obtain ⟨V_M, _, _, _, G_M, hCM, hFM, hRM, _, _, hMC, hMU0, hMU1, hMT0, hMT1, _, _, _, _⟩ :=
    theorem1_sufficient hd hadmTop
  -- Combine into `V := (V_T ⊕ V_U) ⊕ V_M` with `G := (G_T.sum G_U).sum G_M`!
  let V := (V_T ⊕ V_U) ⊕ V_M
  let : MeasurableSpace (V_T ⊕ V_U) := borel (V_T ⊕ V_U)
  have : BorelSpace (V_T ⊕ V_U) := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let G := (G_T.sum G_U).sum G_M
  obtain ⟨ν_T⟩ := flatThree_hasInvariantProb_T hd (genVec d T0) (genVec d T1) (genVec d M)
  have hProb : G.HasInvariantProb :=
    ⟨ColorGraph.InvariantProb.extendLeft G_M (ColorGraph.InvariantProb.extendLeft G_U ν_T)⟩
  have hposT := flatThree_pos_T hd hdT0 hdT1 hadm.d_mem
  have hposU := flatThree_pos_U hd hdU0 hdU1 hadm.d_mem
  have hGT_side : ∀ s : Bool, G_T.clopenSide s = (if s = false then (T0 : Set ℕ) else (T1 : Set ℕ)) ∧
      G_T.borelSide s = (if s = false then (T0 : Set ℕ) else (T1 : Set ℕ)) := fun s => by
    have hsub1 : (if s = false then (T0 : Set ℕ) else (T1 : Set ℕ)) ⊆ G_T.clopenSide s := fun k hk =>
      hposT.1 s k (by cases s <;> exact hk)
    have hsub2 : G_T.clopenSide s ⊆ G_T.borelSide s := G_T.clopenSide_subset_borelSide s
    have hsub3 : G_T.borelSide s ⊆ (if s = false then (T0 : Set ℕ) else (T1 : Set ℕ)) := fun k hk => by
      have h := flatThree_borelSide_subset_T hd hdT0 hdT1 hadm.d_mem
        (hadm.m_le_u0.trans hadm.u0_le_t0) (hadm.m_le_u1.trans hadm.u1_le_t1)
        hadm.comp_t0 hadm.comp_t1 s hk
      cases s <;> exact h
    exact ⟨Set.Subset.antisymm (hsub2.trans hsub3) hsub1, Set.Subset.antisymm hsub3 (hsub1.trans hsub2)⟩
  have hGU_clop : ∀ s : Bool, G_U.clopenSide s = (if s = false then (U0 : Set ℕ) else (U1 : Set ℕ)) := fun s =>
    Set.Subset.antisymm
      (fun k hk => by
        have h := flatThree_clopenSide_subset_U hd hdU0 hdU1 hadm.d_mem
          hadm.m_le_u0 hadm.m_le_u1 hadm.comp_u0 hadm.comp_u1 s hk
        cases s <;> exact h)
      (fun k hk => hposU.1 s k (by cases s <;> exact hk))
  have hGU_bor : ∀ s : Bool, G_U.borelSide s = Set.univ := fun s =>
    Set.eq_univ_iff_forall.mpr fun k =>
      G_U.borelPerfect_subset_borelSide s (flat_kTreeSpec_borelPerfect bU (flatThree_deg hd _ _ _) k)
  refine ⟨V, inferInstance, inferInstance, inferInstance, G,
    isCantor_sum (isCantor_sum bT.visTreeSpec.isCantor_fullTree bU.kTreeSpec.isCantor_fullTree) hCM,
    ColorGraph.sum_isForest (ColorGraph.sum_isForest bT.visTreeSpec.isForest_toColorGraph bU.kTreeSpec.isForest_toColorGraph) hFM,
    ColorGraph.sum_regular (ColorGraph.sum_regular (flatThree_vis_regular hd _ _ _) (flatThree_k_regular hd _ _ _)) hRM,
    hProb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C(G) = M`
    rw [ColorGraph.sum_clopenPerfect, ColorGraph.sum_clopenPerfect, hMC]
    ext k; simp only [Set.mem_inter_iff]
    exact ⟨fun h => h.2, fun hk => ⟨⟨hposT.2 k hk, hposU.2 k hk⟩, hk⟩⟩
  · -- `C₀(G) = U₀`
    rw [ColorGraph.sum_clopenSide, ColorGraph.sum_clopenSide, (hGT_side false).1, hGU_clop false, hMU0]
    ext k; simp only [↓reduceIte, Set.mem_inter_iff, AddSubmonoid.coe_top, Set.mem_univ, and_true]
    exact ⟨fun h => h.2, fun hk => ⟨hadm.u0_le_t0 hk, hk⟩⟩
  · -- `C₁(G) = U₁`
    rw [ColorGraph.sum_clopenSide, ColorGraph.sum_clopenSide, (hGT_side true).1, hGU_clop true, hMU1]
    ext k; simp only [Bool.true_eq_false, ↓reduceIte, Set.mem_inter_iff, AddSubmonoid.coe_top, Set.mem_univ, and_true]
    exact ⟨fun h => h.2, fun hk => ⟨hadm.u1_le_t1 hk, hk⟩⟩
  · -- `B₀(G) = T₀`
    rw [ColorGraph.sum_borelSide, ColorGraph.sum_borelSide, (hGT_side false).2, hGU_bor false, hMT0]
    simp
  · -- `B₁(G) = T₁`
    rw [ColorGraph.sum_borelSide, ColorGraph.sum_borelSide, (hGT_side true).2, hGU_bor true, hMT1]
    simp
  · -- `B(G) = T₀ ∩ T₁`
    rw [G.borelPerfect_eq_inter,
        ColorGraph.sum_borelSide, ColorGraph.sum_borelSide, (hGT_side false).2, hGU_bor false, hMT0,
        ColorGraph.sum_borelSide, ColorGraph.sum_borelSide, (hGT_side true).2, hGU_bor true, hMT1]
    simp

/-- **Theorem 8 (Paper 3, §9.1)**: Complete iff characterization of `(C, C₀, C₁, B₀, B₁, B)`
for `d`-regular bipartite Cantor graphs (`d ≥ 3`) carrying an invariant probability on clopens
(without requiring minimality). Necessity holds for every finite-color `d`-regular Cantor graph;
sufficiency (`theorem8_sufficient`) realizes every weakly admissible tuple on a `(d + 1)`-colored
Cantor forest. -/
theorem theorem8 {d : ℕ} (hd : 3 ≤ d)
    (M U0 U1 T0 T1 : AddSubmonoid ℕ) (B : Set ℕ) :
    (∃ (V I : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
       (_ : Fintype I) (G : ColorGraph V I),
       IsCantor V ∧ G.Regular d ∧ G.HasInvariantProb ∧
       G.clopenPerfect = (M : Set ℕ) ∧
       G.clopenSide false = (U0 : Set ℕ) ∧
       G.clopenSide true = (U1 : Set ℕ) ∧
       G.borelSide false = (T0 : Set ℕ) ∧
       G.borelSide true = (T1 : Set ℕ) ∧
       G.borelPerfect = B) ↔
    (AdmissibleFiveWeak d M U0 U1 T0 T1 ∧ B = (T0 : Set ℕ) ∩ (T1 : Set ℕ)) := by
  constructor
  · rintro ⟨V, I, _, _, _, _, G, _, hreg, _, hC, hU0, hU1, hT0, hT1, hB⟩
    have hw := G.theorem8_necessary hreg
    have hB_eq := G.borelPerfect_eq_inter
    have hMeq : G.clopenPerfectMonoid = M := SetLike.ext' hC
    have hU0eq : G.clopenSideMonoid false = U0 := SetLike.ext' hU0
    have hU1eq : G.clopenSideMonoid true = U1 := SetLike.ext' hU1
    have hT0eq : G.borelSideMonoid false = T0 := SetLike.ext' hT0
    have hT1eq : G.borelSideMonoid true = T1 := SetLike.ext' hT1
    rw [hMeq, hU0eq, hU1eq, hT0eq, hT1eq] at hw
    rw [hB, hT0, hT1] at hB_eq
    exact ⟨hw, hB_eq⟩
  · rintro ⟨hadm, rfl⟩
    obtain ⟨V, _, _, _, G, hC, _, hR, hP, hCP, hCS0, hCS1, hBS0, hBS1, hBP⟩ :=
      theorem8_sufficient hd hadm
    exact ⟨V, Fin (d + 1), inferInstance, inferInstance, inferInstance, inferInstance, G,
      hC, hR, hP, hCP, hCS0, hCS1, hBS0, hBS1, hBP⟩

end Theorem8Section
end InvariantProb
end Paper3
