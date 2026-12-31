import Paper3.InvProbThm8
import Paper3.InvProbFullSupp
import Paper3.InvProbFlatFull

/-!
# Paper 3, §9.2: Marked full-support probability (`flatFull_fullSupport_U`) and Corollary 9
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace InvariantProb

open TreeSpec BlockTreeSpec PartialForests TreeMarkov Charges TableAlgebra Assembly Theorem1

section Corollary9Section

/-- Full-support invariant probability on the marked space `(flatFullBlockSpec d hd g).kTreeSpec`:
countable average `∑_{N ≥ 0} 2^{-(N+1)} ρ_N` of uniform `BalancedStars` on bounded-`KMark` stars! -/
theorem flatFull_fullSupport_U {d : ℕ} [NeZero d] (hd : 3 ≤ d) (g : Fin d → ℕ) :
    (flatFullBlockSpec d hd g).kTreeSpec.toColorGraph.HasFullSupportInvariantProb := by
  let bspec := flatFullBlockSpec d hd g
  let spec := bspec.kTreeSpec
  -- For each `N : ℕ`, let `S_N` be all allowed stars of `kTreeSpec` whose active `KMark` entries
  -- lie in `boundedKMarkFinset d N`!
  let FinStar (N : ℕ) := Bool × (Fin (d + 1) → Unit ⊕ (Bool × (GBox g × boundedKMarkFinset d N)))
  let liftStar (N : ℕ) (s : FinStar N) : spec.StarData :=
    (s.1, fun c => match s.2 c with
      | Sum.inl () => Sum.inl ()
      | Sum.inr (t', (v, km)) => Sum.inr (t', (v, km.1)))
  let SN (N : ℕ) : Finset spec.StarData :=
    (Finset.univ.image (liftStar N)).filter (· ∈ spec.allowedStar)
  have hmem_SN : ∀ N (st : spec.StarData), st ∈ SN N ↔
      st ∈ spec.allowedStar ∧ ∀ c t' v km, st.2 c = Sum.inr (t', (v, km)) → km ∈ boundedKMarkFinset d N := by
    intro N st
    simp only [SN, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, hall⟩
      refine ⟨hall, fun c t' v km hm => ?_⟩
      dsimp only [liftStar] at hm
      cases hs : s.2 c with
      | inl _ => rw [hs] at hm; cases hm
      | inr p =>
        rw [hs] at hm; injection hm with hp
        have hkm : p.2.2.1 = km := congrArg (fun q : Bool × (GBox g × KMark d) => q.2.2) hp
        rw [← hkm]; exact p.2.2.2
    · rintro ⟨hall, hbd⟩
      let shrinkEdge : (x : Unit ⊕ Bool × GBox g × KMark d) →
          (∀ t' v km, x = Sum.inr (t', v, km) → km ∈ boundedKMarkFinset d N) →
          Unit ⊕ Bool × GBox g × boundedKMarkFinset d N := fun x hx =>
        match x, hx with
        | Sum.inl (), _ => Sum.inl ()
        | Sum.inr (t', v, km), hx => Sum.inr (t', v, ⟨km, hx t' v km rfl⟩)
      have hl : ∀ (x : Unit ⊕ Bool × GBox g × KMark d)
          (hx : ∀ t' v km, x = Sum.inr (t', v, km) → km ∈ boundedKMarkFinset d N),
          (match shrinkEdge x hx with
            | Sum.inl () => Sum.inl () | Sum.inr (t', v, km) => Sum.inr (t', v, km.1)) = x := by
        rintro (⟨⟩ | ⟨t', v, km⟩) hx <;> rfl
      refine ⟨⟨(st.1, fun c => shrinkEdge (st.2 c) (hbd c)), ?_⟩, hall⟩
      exact Prod.ext rfl (funext fun c => hl (st.2 c) (hbd c))
  have hSN_ne : ∀ N, (SN N).Nonempty := fun N => by
    obtain ⟨sv, hsv⟩ := bspec.nonempty_visStar
    have hact : ∃ c0, (sv.2 c0).isRight = true := by
      have hc := flatFull_deg hd g sv hsv
      obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by rw [hc]; omega : 0 < _)
      exact ⟨c0, (Finset.mem_filter.mp hc0).2⟩
    obtain ⟨c0, hc0⟩ := hact
    obtain ⟨pos, _, hpos_inj⟩ := bspec.exists_pos_inj_at sv hsv c0 hc0
    let st := bspec.mkKStar sv pos (KMark.lim ⟨0, by omega⟩)
    refine ⟨st, (hmem_SN N st).mpr ⟨⟨?_, KMark.lim ⟨0, by omega⟩, pos, ?_, ?_⟩, ?_⟩⟩
    · convert hsv using 1; refine Prod.ext rfl (funext fun c => ?_); simp [projStar, st, mkKStar]; cases sv.2 c <;> rfl
    · intro c₁ c₂ h1 h2 hne
      apply hpos_inj c₁ c₂ _ _ hne
      · simp only [st, mkKStar] at h1; cases h : sv.2 c₁ <;> simp [h] at h1 ⊢
      · simp only [st, mkKStar] at h2; cases h : sv.2 c₂ <;> simp [h] at h2 ⊢
    · intro c t' v km hm
      simp only [st, mkKStar] at hm; cases h : sv.2 c with
      | inl _ => rw [h] at hm; cases hm
      | inr p => rw [h] at hm; exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).2.symm
    · intro c t' v km hm
      simp only [st, mkKStar] at hm; cases h : sv.2 c with
      | inl _ => rw [h] at hm; cases hm
      | inr p =>
        rw [h] at hm
        have hkm := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).2
        rw [← hkm]
        have hlim : ∀ n r, ∃ r', (KMark.shift (d := d))^[n] (KMark.lim r) = KMark.lim r' := by
          intro n; induction n with
          | zero => intro r; exact ⟨r, rfl⟩
          | succ n ih =>
            intro r; rw [Function.iterate_succ_apply']
            obtain ⟨r', hr'⟩ := ih r; rw [hr']; exact ⟨r' + 1, rfl⟩
        obtain ⟨r', hr'⟩ := hlim (pos c).1 ⟨0, by omega⟩
        rw [hr']; exact (mem_boundedKMarkFinset _).mpr trivial
  have hflip_SN : ∀ N st, st ∈ SN N → flipBoolStar st ∈ SN N := fun N st hst => by
    rw [hmem_SN] at hst ⊢
    rcases hst with ⟨⟨⟨C, V, hC, hVsum, hproj⟩, v, pos, hinj, hkm⟩, hbd⟩
    refine ⟨⟨⟨C, V, hC, hVsum, ?_⟩, v, pos, ?_, ?_⟩, ?_⟩
    · have hp : bspec.projStar (flipBoolStar st) = flipBoolStar (bspec.projStar st) := by
        refine Prod.ext rfl (funext fun c => ?_)
        dsimp only [projStar, flipBoolStar]; cases st.2 c <;> rfl
      rw [hp, hproj, flipBoolStar_mkFlatStar]; rfl
    · intro c₁ c₂ h1 h2 hne
      apply hinj c₁ c₂ _ _ hne
      · dsimp only [flipBoolStar] at h1; cases h : st.2 c₁ <;> simp [h] at h1 ⊢
      · dsimp only [flipBoolStar] at h2; cases h : st.2 c₂ <;> simp [h] at h2 ⊢
    · intro c t' vis km hm
      dsimp only [flipBoolStar] at hm; cases h : st.2 c with
      | inl _ => rw [h] at hm; cases hm
      | inr p =>
        rw [h] at hm; injection hm with hp
        have hk' : p.2.2 = km := congrArg (fun q : Bool × (GBox g × KMark d) => q.2.2) hp
        rw [← hk']; exact hkm c p.1 p.2.1 p.2.2 h
    · intro c t' vis km hm
      dsimp only [flipBoolStar] at hm; cases h : st.2 c with
      | inl _ => rw [h] at hm; cases hm
      | inr p =>
        rw [h] at hm; injection hm with hp
        have hk' : p.2.2 = km := congrArg (fun q : Bool × (GBox g × KMark d) => q.2.2) hp
        rw [← hk']; exact hbd c p.1 p.2.1 p.2.2 h
  let BN (N : ℕ) : BalancedStars spec :=
    { stars := SN N
      nonempty := hSN_ne N
      allowed := fun s hs => ((hmem_SN N s).mp hs).1
      wStar := fun _ => (1 : ℚ) / ((SN N).card : ℚ)
      wStar_pos := fun _ _ => div_pos one_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hSN_ne N)))
      balanced := fun t₁ t₂ c e => by
        unfold slotMass
        refine Finset.sum_bij (fun s _ => flipBoolStar s) ?_
          (fun s₁ _ s₂ _ h => by have := congrArg flipBoolStar h; rwa [flipBoolStar_invol, flipBoolStar_invol] at this)
          ?_ (fun _ _ => rfl)
        · intro s hs
          simp only [Finset.mem_filter] at hs ⊢
          rcases hs with ⟨hsS, hs1, hsc⟩
          have ht2 : t₂ = !t₁ := by
            have hbp := spec.star_bipartite s ((hmem_SN N s).mp hsS).1 c t₂ e hsc
            change t₂ = !s.1 at hbp; rw [hs1] at hbp; exact hbp
          refine ⟨hflip_SN N s hsS, ?_, ?_⟩
          · dsimp only [flipBoolStar]; rw [hs1, ht2]
          · dsimp only [flipBoolStar]; rw [hsc]; dsimp only; rw [ht2, Bool.not_not]
        · intro s hs
          simp only [Finset.mem_filter] at hs
          rcases hs with ⟨hsS, hs1, hsc⟩
          have ht1 : t₁ = !t₂ := by
            have hbp := spec.star_bipartite s ((hmem_SN N s).mp hsS).1 c t₁ e hsc
            change t₁ = !s.1 at hbp; rw [hs1] at hbp; exact hbp
          refine ⟨flipBoolStar s, ?_, flipBoolStar_invol s⟩
          simp only [Finset.mem_filter]
          refine ⟨hflip_SN N s hsS, ?_, ?_⟩
          · dsimp only [flipBoolStar]; rw [hs1, ht1]
          · dsimp only [flipBoolStar]; rw [hsc]; dsimp only; rw [ht1, Bool.not_not] }
  have htotN : ∀ N, (∑ s ∈ (BN N).stars, (BN N).wStar s) = 1 := fun N => by
    simp only [BN, Finset.sum_const, nsmul_eq_mul]
    have hc : ((SN N).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hSN_ne N)).ne'
    field_simp [hc]
  let ρ : ℕ → spec.toColorGraph.InvariantProb := fun N => balancedStarsToInvariantProb (BN N) (htotN N)
  refine ⟨ColorGraph.InvariantProb.tsumPowHalf ρ, fun U hU ⟨x0, hx0⟩ => ?_⟩
  -- Extract a finite radius `R` such that any `y : FullTree spec` matching `x0` on `ballFinset R` lies in `U`!
  have hopen := hU.isOpen
  rw [isOpen_induced_iff] at hopen
  obtain ⟨W, hWopen, hWeq⟩ := hopen
  have hx0W : x0.1 ∈ W := by
    have : x0 ∈ Subtype.val ⁻¹' W := by rw [hWeq]; exact hx0
    exact this
  have hWmem := hWopen.mem_nhds hx0W
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWmem
  obtain ⟨W1, hW1, W23, hW23, hW123⟩ := hWmem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW23
  obtain ⟨W2, hW2, W3, hW3, hW23sub⟩ := hW23
  rw [nhds_pi, Filter.mem_pi] at hW1 hW2 hW3
  obtain ⟨S1, hS1fin, t1, ht1, hS1sub⟩ := hW1
  obtain ⟨S2, hS2fin, t2, ht2, hS2sub⟩ := hW2
  obtain ⟨S3, hS3fin, t3, ht3, hS3sub⟩ := hW3
  let Sall : Finset (RWord (Fin (d + 1))) := hS1fin.toFinset ∪ hS2fin.toFinset ∪ hS3fin.toFinset
  let R : ℕ := Sall.sup (fun w => w.1.length)
  -- Pick `N` bounding `|z|` for every `KMark.pt z` occurring on any active edge of any active `w ∈ ballFinset R`!
  let kmAbs (km : KMark d) : ℕ := match km with | KMark.pt z => z.natAbs | KMark.lim _ => 0
  let N : ℕ := (RWord.ballFinset (Col := Fin (d + 1)) (R + 1)).sup fun w => kmAbs (x0.1.1 w).2.2.1.2
  -- Restrict `x0` to `ballFinset R` as a valid `(BN N).BareAssign (ballFinset R)`!
  have hstar_in : ∀ w ∈ RWord.ballFinset (Col := Fin (d + 1)) R, (x0.1.1 w).1 = true →
      spec.bareStarAt x0.1.1 w ∈ (BN N).stars := fun w hwR hact => by
    rw [show (BN N).stars = SN N from rfl, hmem_SN]
    refine ⟨x0.2.1.2.2.2.2 w hact, fun c t' v km hm => ?_⟩
    rw [mem_boundedKMarkFinset]
    simp only [bareStarAt] at hm
    by_cases hnb : (x0.1.1 (w.neighbor c)).1 = true
    · simp only [hnb, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hm
      have hkm : (x0.1.1 (w.edgeWord c)).2.2.1.2 = km := congrArg Prod.snd hm.2
      rw [← hkm]
      cases hkv : (x0.1.1 (w.edgeWord c)).2.2.1.2 with
      | lim _ => trivial
      | pt z =>
        have hlen_w := length_le_of_mem_ballFinset hwR
        have hew_len : (w.edgeWord c).1.length ≤ R + 1 := by
          unfold RWord.edgeWord
          split_ifs
          · have hnb_len : (w.neighbor c).1.length ≤ w.1.length + 1 := by
              have h1 := RWord.dist_neighbor w c
              have h2 := RWord.dist_nil w
              have h3 := RWord.dist_nil (w.neighbor c)
              have h4 := RWord.lcp_le_left w.1 (w.neighbor c).1
              have h5 := RWord.lcp_le_right w.1 (w.neighbor c).1
              simp only [RWord.dist] at h1; omega
            omega
          · exact hlen_w.trans (Nat.le_succ R)
        have hmem_ew : w.edgeWord c ∈ RWord.ballFinset (Col := Fin (d + 1)) (R + 1) :=
          RWord.mem_ballFinset hew_len
        have hleN : kmAbs (x0.1.1 (w.edgeWord c)).2.2.1.2 ≤ N := Finset.le_sup (f := fun u => kmAbs (x0.1.1 u).2.2.1.2) hmem_ew
        rw [hkv] at hleN; dsimp only [kmAbs] at hleN
        have hcast : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
        omega
    · simp [hnb] at hm
  let f : (BN N).BareAssign (RWord.ballFinset (Col := Fin (d + 1)) R) :=
    ⟨fun w => if h : (x0.1.1 w.1).1 = true then some ⟨spec.bareStarAt x0.1.1 w.1, hstar_in w.1 w.2 h⟩ else none, by
      refine ⟨⟨RWord.mem_ballFinset (by simp [RWord.nil]), by simp [x0.2.1.1]⟩, ?_, ?_⟩
      · intro w hw0 hsome
        have hact : (x0.1.1 w.1).1 = true := by by_contra hf; simp [hf] at hsome
        have hp := x0.2.1.2.2.1 w.1 hw0 hact
        exact ⟨(isFinSubtree_ballFinset R).2 w.1 w.2 hw0, by simp [hp]⟩
      · intro w s hs c hnb
        have hact : (x0.1.1 w.1).1 = true := by by_contra hf; simp [hf] at hs
        have hseq : s.1 = spec.bareStarAt x0.1.1 w.1 := by
          simp only [hact, ↓reduceDIte, Option.some.injEq] at hs; exact (congrArg Subtype.val hs).symm
        rw [hseq]
        by_cases hnb_act : (x0.1.1 (w.1.neighbor c)).1 = true
        · have hbar : (spec.bareStarAt x0.1.1 w.1).2 c =
              Sum.inr ((x0.1.1 (w.1.neighbor c)).2.1, (x0.1.1 (w.1.edgeWord c)).2.2.1) := by
            simp [bareStarAt, hnb_act]
          rw [hbar]
          refine ⟨⟨spec.bareStarAt x0.1.1 (w.1.neighbor c), hstar_in _ hnb hnb_act⟩,
            by simp only [hnb_act, ↓reduceDIte], rfl, ?_⟩
          simp only [bareStarAt, RWord.neighbor_invol, hact, ↓reduceIte, RWord.edgeWord_symm]
        · simp [bareStarAt, hnb_act]⟩
  obtain ⟨y, hyS, hyMatch, hyBits, hyDM⟩ := (BN N).exists_fullTree_of_bareAssign
    (isFinSubtree_ballFinset R) f x0.1.2.1 (fun j w => x0.1.2.2 w j)
    (fun j u v hu hv hpos hle => by
      have hu' : (x0.1.1 u).1 = true := by
        have hm := (BN N).mem_activeSet.mp hu; by_contra hf; simp [f, hf] at hm
      have hv' : (x0.1.1 v).1 = true := by
        have hm := (BN N).mem_activeSet.mp hv; by_contra hf; simp [f, hf] at hm
      exact x0.2.2.2.2 u v j hu' hv' hpos hle)
  -- Show `y.1.1 w = x0.1.1 w`, `y.1.2.1 w = x0.1.2.1 w`, `y.1.2.2 w = x0.1.2.2 w` for ALL `w ∈ ballFinset R`!
  have hy_eq : ∀ w ∈ RWord.ballFinset (Col := Fin (d + 1)) R,
      y.1.1 w = x0.1.1 w ∧ y.1.2.1 w = x0.1.2.1 w ∧ y.1.2.2 w = x0.1.2.2 w := fun w hwR => by
    have hm := hyMatch w hwR
    by_cases hact : (x0.1.1 w).1 = true
    · simp only [f, hact, ↓reduceDIte] at hm
      have hwA : w ∈ (BN N).activeSet f := (BN N).mem_activeSet.mpr ⟨hwR, by simp [f, hact]⟩
      have hb : y.1.2.1 w = x0.1.2.1 w := hyBits w hwA
      have hd' : y.1.2.2 w = x0.1.2.2 w := funext fun j => hyDM w hwA j
      have hbit0 : (y.1.1 w).2.2.2 = (x0.1.1 w).2.2.2 := by
        rw [← y.2.2.1 w, ← x0.2.2.1 w, hb]
      have hvt : (y.1.1 w).2.1 = (x0.1.1 w).2.1 :=
        congrArg (fun st : spec.StarData => st.1) hm.2
      have hem : (y.1.1 w).2.2.1 = (x0.1.1 w).2.2.1 := by
        by_cases hw0 : w = RWord.nil
        · subst hw0; rw [y.2.1.2.1, x0.2.1.2.1]
        · have hpR : w.parent ∈ RWord.ballFinset (Col := Fin (d + 1)) R :=
            (isFinSubtree_ballFinset R).2 w hwR hw0
          have hp_act : (x0.1.1 w.parent).1 = true := x0.2.1.2.2.1 w hw0 hact
          have hmp := hyMatch w.parent hpR
          simp only [f, hp_act, ↓reduceDIte] at hmp
          let c := lastColor w hw0
          have hnb_c : w.parent.neighbor c = w := (neighbor_getLast_eq_parent (lastColor_spec w hw0)).2
          have hew : w.parent.edgeWord c = w := by
            unfold RWord.edgeWord; rw [hnb_c]
            have hlt : w.parent.1.length < w.1.length := by
              rw [RWord.parent_length]
              exact Nat.sub_lt (Nat.pos_of_ne_zero fun h => hw0 (Subtype.ext (List.eq_nil_of_length_eq_zero h))) Nat.zero_lt_one
            simp [hlt]
          have hst_c := congrFun (congrArg Prod.snd hmp.2) c
          simp only [bareStarAt, hnb_c, hew, hm.1, hact, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hst_c
          exact hst_c.2
      exact ⟨Prod.ext (hm.1.trans hact.symm) (Prod.ext hvt (Prod.ext hem hbit0)), hb, hd'⟩
    · simp only [f, hact] at hm
      have hxf : (x0.1.1 w).1 = false := Bool.eq_false_iff.mpr hact
      have hdx := x0.2.1.2.2.2.1 w hxf
      have hdy := y.2.1.2.2.2.1 w hm
      have hdx2 := x0.2.2.2.1 w hxf
      have hdy2 := y.2.2.2.1 w hm
      exact ⟨Prod.ext (hm.trans hxf.symm) (Prod.ext (hdy.1.trans hdx.1.symm) (Prod.ext (hdy.2.1.trans hdx.2.1.symm) (hdy.2.2.trans hdx.2.2.symm))),
        funext fun n => (hdy2.1 n).trans (hdx2.1 n).symm,
        funext fun j => (hdy2.2 j).trans (hdx2.2 j).symm⟩
  -- Therefore `y ∈ U ∩ (BN N).Supp`, so `ρ N U > 0`, hence `(tsumPowHalf ρ) U > 0`!
  have hyU : y ∈ U := by
    have hyW : y.1 ∈ W := hW123 ⟨hS1sub fun w hw => by
      have hwR : w ∈ RWord.ballFinset (Col := Fin (d + 1)) R := RWord.mem_ballFinset
        (Finset.le_sup (f := fun u : RWord (Fin (d + 1)) => u.1.length)
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hS1fin.mem_toFinset.mpr hw))))
      rw [(hy_eq w hwR).1]; exact mem_of_mem_nhds (ht1 w),
      hW23sub ⟨hS2sub fun w hw => by
        have hwR : w ∈ RWord.ballFinset (Col := Fin (d + 1)) R := RWord.mem_ballFinset
          (Finset.le_sup (f := fun u : RWord (Fin (d + 1)) => u.1.length)
            (Finset.mem_union_left _ (Finset.mem_union_right _ (hS2fin.mem_toFinset.mpr hw))))
        rw [(hy_eq w hwR).2.1]; exact mem_of_mem_nhds (ht2 w),
      hS3sub fun w hw => by
        have hwR : w ∈ RWord.ballFinset (Col := Fin (d + 1)) R := RWord.mem_ballFinset
          (Finset.le_sup (f := fun u : RWord (Fin (d + 1)) => u.1.length)
            (Finset.mem_union_right _ (hS3fin.mem_toFinset.mpr hw)))
        rw [(hy_eq w hwR).2.2]; exact mem_of_mem_nhds (ht3 w)⟩⟩
    have : y ∈ Subtype.val ⁻¹' W := hyW
    rwa [hWeq] at this
  -- The same tree witnesses support for every larger bound, as in §9.2.
  have hpersistent : ∀ N' ≥ N, y ∈ (BN N').Supp := by
    intro N' hN' w hw
    have hstar := (hmem_SN N _).mp (hyS w hw)
    refine (hmem_SN N' _).mpr ⟨hstar.1, ?_⟩
    intro c t v km hm
    have h := hstar.2 c t v km hm
    rw [mem_boundedKMarkFinset] at h ⊢
    cases km with
    | lim _ => trivial
    | pt z => exact le_trans h (Int.ofNat_le.mpr hN')
  have hpos : ∀ N' ≥ N, 0 < (ρ N').val U := fun N' hN' =>
    balancedStarsToInvariantProb_pos (BN N') (htotN N') hU hyU (hpersistent N' hN')
  exact ColorGraph.InvariantProb.tsumPowHalf_pos ρ hU (hpos N le_rfl)

/-- **Corollary 9 (Paper 3, §9.2)**: For any `d ≥ 3` and additive submonoids `d ∈ M ≤ S ⊆ ℕ`,
there exists a `d`-regular `(d + 1)`-colored Cantor
forest carrying a full-support invariant probability on clopens with
`C = C₀ = C₁ = M` and `B = B₀ = B₁ = S`! -/
theorem corollary9 {d : ℕ} (hd : 3 ≤ d)
    {M S : AddSubmonoid ℕ} (hdM : d ∈ M) (hMS : M ≤ S) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.HasFullSupportInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = (M : Set ℕ) ∧
      G.clopenSide true = (M : Set ℕ) ∧
      G.borelPerfect = (S : Set ℕ) ∧
      G.borelSide false = (S : Set ℕ) ∧
      G.borelSide true = (S : Set ℕ) := by
  have : NeZero d := ⟨by omega⟩
  have hdS : d ∈ S := hMS hdM
  -- Unmarked space `G_S` with all 6 spectra `= S` and full-support invariant probability.
  let bS := flatFullBlockSpec d hd (genVec d S)
  let V_S := FullTree bS.visTreeSpec
  let : MeasurableSpace V_S := borel V_S
  have : BorelSpace V_S := ⟨rfl⟩
  let G_S := bS.visTreeSpec.toColorGraph
  -- Marked space `G_M` with `C = C₀ = C₁ = M`, `B = B₀ = B₁ = ℕ`, and full-support invariant probability.
  let bM := flatFullBlockSpec d hd (genVec d M)
  let V_M := FullTree bM.kTreeSpec
  let : MeasurableSpace V_M := borel V_M
  have : BorelSpace V_M := ⟨rfl⟩
  let G_M := bM.kTreeSpec.toColorGraph
  -- Verify spectra of `G_S`:
  have hGS_bor_sub : ∀ s : Bool, G_S.borelSide s ⊆ (S : Set ℕ) := fun s k hk => by
    rw [G_S.mem_borelSide_iff_load] at hk
    obtain ⟨ℓ, hcov, hborel⟩ := hk
    let ℓt := G_S.trimLoad s k ℓ
    have hvalid_t := G_S.trimLoad_valid s k hcov.toValidLoad
    have hborel_t := G_S.trimLoad_borel s k hborel
    let : MeasurableSpace (FullTree (bS.cyclicTreeSpec 0)) := borel _
    have : BorelSpace (FullTree (bS.cyclicTreeSpec 0)) := ⟨rfl⟩
    let ℓ' : FullTree (bS.cyclicTreeSpec 0) → Fin (d + 1) → ℕ := fun x c => ℓt (bS.forgetZMod1 x) c
    have hvalid' : (bS.cyclicTreeSpec 0).toColorGraph.ValidLoad ℓ' :=
      ⟨fun x c h => hvalid_t.off _ c h,
       fun x c h => by
         change ℓt (bS.forgetZMod1 ((bS.cyclicTreeSpec 0).fullTurn c x)) c = _
         rw [bS.forgetZMod1_turn c x]; exact hvalid_t.symm _ c h⟩
    have hle_k : ∀ x c, ℓ' x c ≤ k := fun x c =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
        (G_S.trimLoad_sum_le hcov (bS.forgetZMod1 x))
    exact flatFull_cyclic_excl hd hdS 0 (Nat.coprime_one_right d) s k ℓ' hvalid'
      (fun f => bS.continuous_forgetZMod1.measurable (hborel_t f)) hle_k
      (fun x hx => (G_S.trimLoad_source_eq hcov (x := bS.forgetZMod1 x) hx).ge)
      (fun x hx => G_S.trimLoad_target_le hcov (x := bS.forgetZMod1 x) hx)
  have hGS_all : G_S.clopenPerfect = (S : Set ℕ) ∧
      (∀ s, G_S.clopenSide s = (S : Set ℕ)) ∧
      (∀ s, G_S.borelSide s = (S : Set ℕ)) ∧
      G_S.borelPerfect = (S : Set ℕ) := by
    have h1 : (S : Set ℕ) ⊆ G_S.clopenPerfect := flatFull_pos_T hd hdS
    have h2 : ∀ s, G_S.borelSide s = (S : Set ℕ) := fun s =>
      Set.Subset.antisymm (hGS_bor_sub s)
        (h1.trans ((G_S.clopenPerfect_subset_clopenSide s).trans (G_S.clopenSide_subset_borelSide s)))
    have h3 : ∀ s, G_S.clopenSide s = (S : Set ℕ) := fun s =>
      Set.Subset.antisymm ((G_S.clopenSide_subset_borelSide s).trans (hGS_bor_sub s))
        (h1.trans (G_S.clopenPerfect_subset_clopenSide s))
    have h4 : G_S.clopenPerfect = (S : Set ℕ) :=
      Set.Subset.antisymm ((G_S.clopenPerfect_subset_clopenSide false).trans (h3 false).subset) h1
    have h5 : G_S.borelPerfect = (S : Set ℕ) := by rw [G_S.borelPerfect_eq_inter, h2 false, h2 true, Set.inter_self]
    exact ⟨h4, h3, h2, h5⟩
  -- Verify spectra of `G_M`:
  have hGM_clop_sub : ∀ s : Bool, G_M.clopenSide s ⊆ (M : Set ℕ) := fun s k hk => by
    rw [G_M.mem_clopenSide_iff_load] at hk
    obtain ⟨ℓ, hcov, hlc⟩ := hk
    let ℓt := G_M.trimLoad s k ℓ
    have hvalid_t := G_M.trimLoad_valid s k hcov.toValidLoad
    have hlc_t := G_M.trimLoad_lc s k hlc
    have hle_k : ∀ x c, ℓt x c ≤ k := fun x c =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (G_M.trimLoad_sum_le hcov x)
    obtain ⟨N, _, hdvd, ℓ', hvalid', hlc', hle_k', hlo', hhi'⟩ :=
      bM.lemma5_finite_observations s k (fun _ => k) (fun _ => k) ℓt hvalid_t hlc_t hle_k
        (fun x hx => (G_M.trimLoad_source_eq hcov hx).ge) (fun x hx => G_M.trimLoad_target_le hcov hx)
    let : MeasurableSpace (FullTree (bM.cyclicTreeSpec N)) := borel _
    have : BorelSpace (FullTree (bM.cyclicTreeSpec N)) := ⟨rfl⟩
    have hcop : Nat.Coprime d (2 * N + 1) := by
      obtain ⟨t, rfl⟩ := hdvd
      rw [show 2 * (d * t) + 1 = d * (2 * t) + 1 by ring]
      exact (Nat.coprime_mul_left_add_right d 1 (2 * t)).mpr (Nat.coprime_one_right d)
    exact flatFull_cyclic_excl hd hdM N hcop s k ℓ' hvalid' (IsBorelMap.of_lc hlc') hle_k' hlo' hhi'
  have hGM_all : G_M.clopenPerfect = (M : Set ℕ) ∧
      (∀ s, G_M.clopenSide s = (M : Set ℕ)) ∧
      (∀ s, G_M.borelSide s = Set.univ) ∧
      G_M.borelPerfect = Set.univ := by
    have h1 : (M : Set ℕ) ⊆ G_M.clopenPerfect := flatFull_pos_U hd hdM
    have h2 : ∀ s, G_M.clopenSide s = (M : Set ℕ) := fun s =>
      Set.Subset.antisymm (hGM_clop_sub s) (h1.trans (G_M.clopenPerfect_subset_clopenSide s))
    have h3 : G_M.clopenPerfect = (M : Set ℕ) :=
      Set.Subset.antisymm ((G_M.clopenPerfect_subset_clopenSide false).trans (h2 false).subset) h1
    have h4 : G_M.borelPerfect = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun k => flat_kTreeSpec_borelPerfect bM (flatFull_deg hd _) k
    have h5 : ∀ s, G_M.borelSide s = Set.univ := fun s =>
      Set.eq_univ_iff_forall.mpr fun k => G_M.borelPerfect_subset_borelSide s (h4.symm ▸ trivial)
    exact ⟨h3, h2, h5, h4⟩
  -- Take disjoint union `G_S.sum G_M` with average full-support invariant probability!
  let V := V_S ⊕ V_M
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let G := G_S.sum G_M
  have hMS_inter : (S : Set ℕ) ∩ (M : Set ℕ) = (M : Set ℕ) := Set.inter_eq_right.mpr hMS
  refine ⟨V, inferInstance, inferInstance, inferInstance, G,
    isCantor_sum bS.visTreeSpec.isCantor_fullTree bM.kTreeSpec.isCantor_fullTree,
    ColorGraph.sum_isForest bS.visTreeSpec.isForest_toColorGraph bM.kTreeSpec.isForest_toColorGraph,
    ColorGraph.sum_regular (flatFull_vis_regular hd _) (flatFull_k_regular hd _),
    ColorGraph.HasFullSupportInvariantProb.sum (flatFull_fullSupport_T hd _) (flatFull_fullSupport_U hd _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ColorGraph.sum_clopenPerfect, hGS_all.1, hGM_all.1, hMS_inter]
  · rw [ColorGraph.sum_clopenSide, hGS_all.2.1 false, hGM_all.2.1 false, hMS_inter]
  · rw [ColorGraph.sum_clopenSide, hGS_all.2.1 true, hGM_all.2.1 true, hMS_inter]
  · rw [ColorGraph.sum_borelPerfect, hGS_all.2.2.2, hGM_all.2.2.2, Set.inter_univ]
  · rw [ColorGraph.sum_borelSide, hGS_all.2.2.1 false, hGM_all.2.2.1 false, Set.inter_univ]
  · rw [ColorGraph.sum_borelSide, hGS_all.2.2.1 true, hGM_all.2.2.1 true, Set.inter_univ]

end Corollary9Section

end InvariantProb
end Paper3
