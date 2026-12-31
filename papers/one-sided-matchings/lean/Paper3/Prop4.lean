import Paper3.Loads
import Paper3.FiniteObs
import Paper3.EdgeGames
import Paper3.TableElimination

/-!
# Paper 3, §3.4: Proposition 4 (Borel perfect matching on 1 copy, clopen spectra `dℕ₀`)

For every degree `d ≥ 3`,
constructs a `d`-regular Cantor forest with `d + 1` colors (`FullTree (prop4BlockSpec d hd).kTreeSpec`)
such that:
- `B = B₀ = B₁ = ℕ` (there is a Borel perfect matching on 1 copy via the Borel phase `KMark.phase`), and
- `C = C₀ = C₁ = {k | d ∣ k}` (combining Lemma 5 `FiniteObs`, Lemma A.3 `EdgeGames`,
  and `TableAlgebra.cyclic_dvd_of_table`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Prop4

open TreeSpec BlockTreeSpec TableAlgebra

/-! ### The `BlockTreeSpec d` for Proposition 4 (§3.1–§3.2) -/

/-- Exact-degree-`d` bipartite visible star spec with `d + 1` colors and trivial visible mark `Unit`. -/
@[reducible] def prop4BlockSpec (d : ℕ) [NeZero d] (hd : 3 ≤ d) : BlockTreeSpec d where
  VType := Bool
  side := id
  Vis := Unit
  Col := Fin (d + 1)
  visStar := {st |
    (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight).card = d ∧
    ∀ c t' u, st.2 c = Sum.inr (t', u) → t' = !st.1}
  visStar_deg := fun st hst => by
    refine ⟨?_, ?_⟩
    · have : (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight).card = d := hst.1
      omega
    · exact le_of_eq hst.1
  visStar_bipartite := fun st hst c t' u hm => hst.2 c t' u hm
  visStar_extend := fun st hst c t' u hm => by
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let S : Finset (Fin (d + 1)) := insert c (Finset.univ.image rest)
    have hnot : c ∉ Finset.univ.image rest := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hrest_ne
    have hcard_S : S.card = d := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hrest_inj]
      simp; omega
    let st' : Bool × (Fin (d + 1) → Unit ⊕ Bool × Unit) :=
      (t', fun c' => if c' ∈ S then Sum.inr (!t', ()) else Sum.inl ())
    have ht' : (!t') = st.1 := by rw [hst.2 c t' u hm, Bool.not_not]
    refine ⟨st', ⟨?_, ?_⟩, rfl, ?_⟩
    · have hfilt : (Finset.univ.filter fun c' : Fin (d + 1) => (st'.2 c').isRight) = S := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, st']
        by_cases hc' : c' ∈ S <;> simp [hc']
      rw [hfilt]; exact hcard_S
    · intro c' t'' u' h'
      simp only [st'] at h'
      by_cases hc' : c' ∈ S
      · simp only [hc', ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h'; exact h'.1.symm
      · simp [hc'] at h'
    · have hcS : c ∈ S := Finset.mem_insert_self c _
      simp only [st', hcS, ↓reduceIte, ht']
  nonempty_visStar := by
    let S : Finset (Fin (d + 1)) := Finset.univ.erase ⟨d, Nat.lt_succ_self d⟩
    let st₀ : Bool × (Fin (d + 1) → Unit ⊕ Bool × Unit) :=
      (false, fun c => if c ∈ S then Sum.inr (true, ()) else Sum.inl ())
    refine ⟨st₀, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun c : Fin (d + 1) => (st₀.2 c).isRight) = S := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, st₀]
        by_cases hc : c ∈ S <;> simp [hc]
      rw [hfilt]; simp [S]
    · intro c t' u h
      simp only [st₀] at h
      by_cases hc : c ∈ S
      · simp only [hc, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1.symm
      · simp [hc] at h

/-- Construct an allowed star of `(prop4BlockSpec d hd).cyclicTreeSpec N` centered at `sideVal : Bool`
with active colors given by `C : Fin d → Fin (d + 1)` and cyclic marks `t + i`. -/
def cyclicBlockStar (d : ℕ) [NeZero d] (hd : 3 ≤ d) (N : ℕ) (sideVal : Bool)
    (C : Fin d → Fin (d + 1)) (t : ZMod (2 * N + 1)) :
    ((prop4BlockSpec d hd).cyclicTreeSpec N).StarData :=
  (sideVal, fun c =>
    if h : ∃ i : Fin d, C i = c then
      Sum.inr (!sideVal, ((), t + ((Classical.choose h).1 : ZMod (2 * N + 1))))
    else Sum.inl ())

/-- `cyclicBlockStar` is an allowed star of `(prop4BlockSpec d hd).cyclicTreeSpec N`. -/
theorem cyclicBlockStar_mem (d : ℕ) [NeZero d] (hd : 3 ≤ d) (N : ℕ) (sideVal : Bool)
    (C : Fin d → Fin (d + 1)) (hC : Function.Injective C) (t : ZMod (2 * N + 1)) :
    cyclicBlockStar d hd N sideVal C t ∈ ((prop4BlockSpec d hd).cyclicTreeSpec N).allowedStar := by
  let bspec := prop4BlockSpec d hd
  let st := cyclicBlockStar d hd N sideVal C t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hfilt : (Finset.univ.filter fun c : Fin (d + 1) => ((bspec.projStar st).2 c).isRight) =
        Finset.univ.image C := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, projStar, st, cyclicBlockStar]
      by_cases h : ∃ i : Fin d, C i = c
      · simp [h]
      · simp [h]
    rw [hfilt, Finset.card_image_of_injective _ hC]; simp
  · intro c t' u hm
    simp only [projStar, cyclicBlockStar] at hm
    split_ifs at hm with h
    exact (Prod.mk.inj (Sum.inr.inj hm)).1.symm
  · -- Witnessing cyclic block `t + pos c`!
    let pos (c : Fin (d + 1)) : Fin d :=
      if h : ∃ i : Fin d, C i = c then Classical.choose h else ⟨0, by omega⟩
    refine ⟨t, pos, ?_, ?_⟩
    · intro c₁ c₂ h1 h2 hne
      simp only [cyclicBlockStar] at h1 h2
      have he1 : ∃ i : Fin d, C i = c₁ := by by_contra hf; simp [hf] at h1
      have he2 : ∃ i : Fin d, C i = c₂ := by by_contra hf; simp [hf] at h2
      intro heq
      simp only [pos, dite_eq_left he1, dite_eq_left he2] at heq
      have hc1 := Classical.choose_spec he1
      have hc2 := Classical.choose_spec he2
      rw [← heq] at hc2
      exact hne (hc1.symm.trans hc2)
    · intro c t' vis m hm
      simp only [cyclicBlockStar] at hm
      split_ifs at hm with h
      have h2 := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).2
      rw [← h2]
      simp only [pos, dite_eq_left h]

/-- **Proposition 4 (§3.4)**: For every `d ≥ 3`,
there exists a `d`-regular Cantor forest with `d + 1` colors whose Borel spectra are all of `ℕ`
while all three clopen spectra equal `{k | d ∣ k}`. -/
theorem proposition4 (d : ℕ) (hd : 3 ≤ d) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧
      G.IsForest ∧
      G.Regular d ∧
      (∀ k, k ∈ G.borelPerfect) ∧
      (∀ s k, k ∈ G.borelSide s) ∧
      (∀ k, k ∈ G.clopenPerfect ↔ d ∣ k) ∧
      (∀ s k, k ∈ G.clopenSide s ↔ d ∣ k) := by
  have : NeZero d := ⟨by omega⟩
  let bspec := prop4BlockSpec d hd
  let spec := bspec.kTreeSpec
  let V := TreeSpec.FullTree spec
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let G := spec.toColorGraph
  have hCantor : IsCantor V := spec.isCantor_fullTree
  have hForest : G.IsForest := spec.isForest_toColorGraph
  have hReg : G.Regular d := spec.regular_toColorGraph fun st hst => by
    have hproj : (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight) =
        (Finset.univ.filter fun c : Fin (d + 1) => ((bspec.projStar st).2 c).isRight) := by
      refine Finset.filter_congr fun c _ => ?_
      simp only [projStar]
      cases st.2 c with
      | inl _ => simp
      | inr p => rcases p with ⟨_, _, _⟩; simp
    rw [hproj]; exact hst.1.1
  -- Step 1: Borel perfect matching on 1 copy via `KMark.phase` (§3.1).
  have h1_borel : 1 ∈ G.borelPerfect := by
    rw [G.mem_borelPerfect_iff_load]
    let ℓ₁ (x : V) (c : Fin (d + 1)) : ℕ :=
      if (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0 then 1 else 0
    have hvalid : G.ValidLoad ℓ₁ := by
      refine ⟨fun x c hnot => ?_, fun x c hact => ?_⟩
      · have hnot' : ¬ (x.1.1 (RWord.single c)).1 = true := hnot
        simp [ℓ₁, hnot']
      · have hact' : (x.1.1 (RWord.single c)).1 = true := hact
        have hact'' : ((spec.fullTurn c x).1.1 (RWord.single c)).1 = true := G.stays c x hact
        have hmark : ((spec.fullTurn c x).1.1 (RWord.single c)).2.2.1 = (x.1.1 (RWord.single c)).2.2.1 := by
          rw [spec.fullTurn_val_of_active c hact']
          simp [TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw, RWord.rerootEdge,
            show RWord.single c ≠ RWord.nil from fun h => by
              have := congrArg (fun u : RWord (Fin (d + 1)) => u.1.length) h
              simp [RWord.single, RWord.nil] at this]
        change ℓ₁ (spec.fullTurn c x) c = ℓ₁ x c
        simp only [ℓ₁, hact', hact'', hmark]
    have htotal : ∀ x : V, ∑ c : Fin (d + 1), ℓ₁ x c = 1 := fun x => by
      have hstar := x.2.1.2.2.2.2 RWord.nil x.2.1.1
      obtain ⟨v, pos, hpos_inj, hpos_shift⟩ := hstar.2
      obtain ⟨r0, hr0_zero, hr0_uniq⟩ := KMark.existsUnique_phase_zero v
      let Act : Finset (Fin (d + 1)) := Finset.univ.filter fun c => (x.1.1 (RWord.single c)).1 = true
      have hAct_card : Act.card = d := by
        convert hReg x using 2
        ext c
        simp [Act, G, TreeSpec.toColorGraph]
      have hpos_injOn : Set.InjOn pos Act := by
        intro c₁ hc₁ c₂ hc₂ heq
        by_contra hne
        have h1 : ((spec.bareStarAt x.1.1 RWord.nil).2 c₁).isRight = true := by
          simp [TreeSpec.bareStarAt, RWord.neighbor_nil, (Finset.mem_filter.mp hc₁).2]
        have h2 : ((spec.bareStarAt x.1.1 RWord.nil).2 c₂).isRight = true := by
          simp [TreeSpec.bareStarAt, RWord.neighbor_nil, (Finset.mem_filter.mp hc₂).2]
        exact hpos_inj c₁ c₂ h1 h2 hne heq
      have himg : Act.image pos = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hpos_injOn, hAct_card]; simp
      obtain ⟨c0, hc0_act, hc0_pos⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ r0)
      have hmark_eq : ∀ c ∈ Act, (x.1.1 (RWord.single c)).2.2.1.2 = KMark.shift^[((pos c).1)] v := fun c hc => by
        have hact_c : (x.1.1 (RWord.single c)).1 = true := (Finset.mem_filter.mp hc).2
        have hew : (RWord.nil : RWord (Fin (d + 1))).edgeWord c = RWord.single c := by
          unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
        have hm : (spec.bareStarAt x.1.1 RWord.nil).2 c =
            Sum.inr ((x.1.1 (RWord.single c)).2.1, (x.1.1 (RWord.single c)).2.2.1) := by
          simp only [TreeSpec.bareStarAt, RWord.neighbor_nil, hact_c, ↓reduceIte, hew]
        exact hpos_shift c _ _ _ hm
      have hphase_iff : ∀ c : Fin (d + 1),
          ((x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0) ↔ c = c0 := by
        intro c
        constructor
        · rintro ⟨hc_act, hph⟩
          have hcA : c ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_act⟩
          rw [hmark_eq c hcA] at hph
          have hpos_eq : pos c = r0 := hr0_uniq (pos c) hph
          exact hpos_injOn hcA hc0_act (hpos_eq.trans hc0_pos.symm)
        · rintro rfl
          refine ⟨(Finset.mem_filter.mp hc0_act).2, ?_⟩
          rw [hmark_eq c hc0_act, hc0_pos]; exact hr0_zero
      have hsum : (∑ c : Fin (d + 1), ℓ₁ x c) = ∑ c : Fin (d + 1), if c = c0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [ℓ₁, hphase_iff c]
      rw [hsum]; simp
    have hborel : IsBorelMap ℓ₁ := by
      apply isBorelMap_pi
      intro c
      have hcont_act : Continuous (fun x : V => (x.1.1 (RWord.single c)).1) :=
        continuous_fst.comp ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal))
      have hcont_mark : Continuous (fun x : V => (x.1.1 (RWord.single c)).2.2.1.2) :=
        continuous_snd.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
          ((continuous_apply (RWord.single c)).comp (continuous_fst.comp continuous_subtypeVal)))
      have hS_meas : MeasurableSet {x : V | (x.1.1 (RWord.single c)).1 = true ∧
          KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} := by
        have h1 : MeasurableSet {x : V | (x.1.1 (RWord.single c)).1 = true} :=
          (isClosed_eq hcont_act continuous_const).measurableSet
        let : MeasurableSpace (KMark d) := borel (KMark d)
        have : BorelSpace (KMark d) := ⟨rfl⟩
        have hph : MeasurableSet (KMark.phase ⁻¹' {(0 : Fin d)}) := KMark.isBorelMap_phase 0
        have h2 : MeasurableSet {x : V | KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} :=
          hph.preimage hcont_mark.measurable
        exact h1.inter h2
      intro n
      by_cases hn1 : n = 1
      · subst hn1
        have hEq : (fun x : V => ℓ₁ x c) ⁻¹' {1} =
            {x : V | (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0} := by
          ext x; simp [ℓ₁]
        rw [hEq]; exact hS_meas
      · by_cases hn0 : n = 0
        · subst hn0
          have hEq : (fun x : V => ℓ₁ x c) ⁻¹' {0} =
              {x : V | (x.1.1 (RWord.single c)).1 = true ∧ KMark.phase (x.1.1 (RWord.single c)).2.2.1.2 = 0}ᶜ := by
            ext x; simp [ℓ₁]
          rw [hEq]; exact hS_meas.compl
        · have hEq : (fun x : V => ℓ₁ x c) ⁻¹' {n} = ∅ := by
            ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, ℓ₁]
            split_ifs <;> omega
          rw [hEq]; exact MeasurableSet.empty
    exact ⟨ℓ₁, ⟨hvalid, htotal⟩, hborel⟩
  have hborel_all : ∀ k, k ∈ G.borelPerfect := fun k => by
    induction k with
    | zero => exact G.borelPerfectMonoid.zero_mem
    | succ k ih => exact G.borelPerfectMonoid.add_mem ih h1_borel
  -- Step 2: Clopen spectra equal `{k | d ∣ k}`!
  have hclopen_of_dvd : ∀ k, d ∣ k → k ∈ G.clopenPerfect := by
    rintro k ⟨q, rfl⟩
    induction q with
    | zero => exact G.clopenPerfectMonoid.zero_mem
    | succ q ih =>
      rw [Nat.mul_succ]
      exact G.clopenPerfectMonoid.add_mem ih (G.degree_mem_clopenPerfect hReg)
  have hdvd_of_clopenSide : ∀ s k, k ∈ G.clopenSide s → d ∣ k := by
    intro s k hk
    rw [G.mem_clopenSide_iff_load] at hk
    obtain ⟨ℓ0, hcov0, hlc0⟩ := hk
    let ℓ := G.trimLoad s k ℓ0
    have hvalid : G.ValidLoad ℓ := G.trimLoad_valid s k hcov0.toValidLoad
    have hlc : IsLocallyConstant ℓ := G.trimLoad_lc s k hlc0
    have hle_k : ∀ x c, ℓ x c ≤ k := fun x c =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (G.trimLoad_sum_le hcov0 x)
    have hlo : ∀ x, bspec.side (x.1.1 RWord.nil).2.1 = s →
        k ≤ ∑ c : Fin (d + 1), ℓ x c := fun x hx => le_of_eq (G.trimLoad_source_eq hcov0 hx).symm
    have hhi : ∀ x, bspec.side (x.1.1 RWord.nil).2.1 = !s →
        ∑ c : Fin (d + 1), ℓ x c ≤ k := fun x _ => G.trimLoad_sum_le hcov0 x
    -- Apply Lemma 5 (`FiniteObs`) to pass from `KMark d` to `ZMod (2 * N + 1)` with `d ∣ N`!
    obtain ⟨N, hNpos, hNdvd, ℓc, hvalid_c, hlc_c, hle_c, hlo_c, hhi_c⟩ :=
      bspec.lemma5_finite_observations s k (fun _ => k) (fun _ => k) ℓ hvalid hlc hle_k hlo hhi
    -- Apply Lemma A.3 (`EdgeGames`) on `bspec.cyclicTreeSpec N`!
    let cspec := bspec.cyclicTreeSpec N
    let : MeasurableSpace (TreeSpec.FullTree cspec) := borel _
    have : BorelSpace (TreeSpec.FullTree cspec) := ⟨rfl⟩
    have : NeZero (2 * N + 1) := ⟨by omega⟩
    obtain ⟨val, _, hval_lo, hval_hi⟩ :=
      lemmaA3_edge_games cspec s k (fun _ => k) (fun _ => k) ℓc hvalid_c
        (IsBorelMap.of_lc hlc_c) hle_c hlo_c hhi_c
    -- Define `f : Fin (d + 1) → ZMod (2 * N + 1) → ℕ` from `val`!
    have hkind_ex : ∀ (c : Fin (d + 1)) (t : ZMod (2 * N + 1)),
        ∃ st ∈ cspec.allowedStar, st.1 = s ∧ st.2 c = Sum.inr (!s, ((), t)) := fun c t => by
      obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
      let C := placeFirst (by omega : 1 ≤ d) c rest
      have hC_inj := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
      refine ⟨cyclicBlockStar d hd N s C t, cyclicBlockStar_mem d hd N s C hC_inj t, rfl, ?_⟩
      have hex : ∃ i : Fin d, C i = c := ⟨⟨0, by omega⟩, by simp [C, placeFirst]⟩
      have h0 : Classical.choose hex = ⟨0, by omega⟩ :=
        hC_inj ((Classical.choose_spec hex).trans (by simp [placeFirst]))
      simp [cyclicBlockStar, hex, h0]
    let mkKind (c : Fin (d + 1)) (t : ZMod (2 * N + 1)) : EdgeKind cspec s :=
      ⟨c, s, !s, ((), t), rfl, rfl, hkind_ex c t⟩
    let f (c : Fin (d + 1)) (t : ZMod (2 * N + 1)) : ℕ := val (mkKind c t)
    have hEK_ext : ∀ κ₁ κ₂ : EdgeKind cspec s,
        κ₁.col = κ₂.col → κ₁.src = κ₂.src → κ₁.tgt = κ₂.tgt → κ₁.mark = κ₂.mark → κ₁ = κ₂ := by
      rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl rfl; rfl
    -- Every block `(C, t)` gives BOTH `k ≤ ∑ f (C i) (t + i)` (at side `s`) AND `∑ f (C i) (t + i) ≤ k` (at side `!s`)!
    have hsum : ∀ (C : Fin d → Fin (d + 1)) (t : ZMod (2 * N + 1)),
        Function.Injective C → ∑ i : Fin d, f (C i) (t + (i.1 : ZMod (2 * N + 1))) = k := by
      intro C t hC
      let stS := cyclicBlockStar d hd N s C t
      let stT := cyclicBlockStar d hd N (!s) C t
      have hstS := cyclicBlockStar_mem d hd N s C hC t
      have hstT := cyclicBlockStar_mem d hd N (!s) C hC t
      have hlo_st := hval_lo stS hstS rfl
      have hhi_st := hval_hi stT hstT rfl
      have hbij_S : (∑ idx : StarIdx cspec stS,
            val ⟨idx.1, stS.1, (cspec.starEnd stS idx).1, (cspec.starEnd stS idx).2,
              rfl, by exact cspec.star_bipartite stS hstS idx.1 _ _ (cspec.starEnd_spec stS idx),
              ⟨stS, hstS, rfl, cspec.starEnd_spec stS idx⟩⟩) =
          ∑ i : Fin d, f (C i) (t + (i.1 : ZMod (2 * N + 1))) := by
        refine Finset.sum_bij (fun idx _ =>
            Classical.choose (show ∃ i : Fin d, C i = idx.1 by
              by_contra hf; have := idx.2; simp [stS, cyclicBlockStar, hf] at this))
          (fun _ _ => Finset.mem_univ _)
          (fun idx₁ _ idx₂ _ heq => by
            apply Subtype.ext
            have h1 : ∃ i : Fin d, C i = idx₁.1 := by by_contra hf; have := idx₁.2; simp [stS, cyclicBlockStar, hf] at this
            have h2 : ∃ i : Fin d, C i = idx₂.1 := by by_contra hf; have := idx₂.2; simp [stS, cyclicBlockStar, hf] at this
            rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq])
          (fun i _ => ⟨⟨C i, by simp [stS, cyclicBlockStar, show ∃ j : Fin d, C j = C i from ⟨i, rfl⟩]⟩,
            Finset.mem_univ _, hC (Classical.choose_spec (show ∃ j : Fin d, C j = C i from ⟨i, rfl⟩))⟩)
          (fun idx _ => by
            have h1 : ∃ i : Fin d, C i = idx.1 := by by_contra hf; have := idx.2; simp [stS, cyclicBlockStar, hf] at this
            have hse : cspec.starEnd stS idx = (!s, ((), t + ((Classical.choose h1).1 : ZMod (2 * N + 1)))) := by
              have := cspec.starEnd_spec stS idx
              simp only [stS, cyclicBlockStar, dite_eq_left h1, Sum.inr.injEq] at this
              exact this.symm
            have hc_eq : C (Classical.choose h1) = idx.1 := Classical.choose_spec h1
            dsimp only [f, mkKind]
            exact congrArg val (hEK_ext _ _ hc_eq.symm rfl (congrArg Prod.fst hse) (congrArg Prod.snd hse)))
      have hbij_T : (∑ idx : StarIdx cspec stT,
            val ⟨idx.1, (cspec.starEnd stT idx).1, stT.1, (cspec.starEnd stT idx).2,
              by
                have hbip := cspec.star_bipartite stT hstT idx.1 _ _ (cspec.starEnd_spec stT idx)
                change cspec.side (cspec.starEnd stT idx).1 = !(!s) at hbip
                rw [Bool.not_not] at hbip; exact hbip,
              rfl, (cspec.extHR stT hstT idx).hex⟩) =
          ∑ i : Fin d, f (C i) (t + (i.1 : ZMod (2 * N + 1))) := by
        refine Finset.sum_bij (fun idx _ =>
            Classical.choose (show ∃ i : Fin d, C i = idx.1 by
              by_contra hf; have := idx.2; simp [stT, cyclicBlockStar, hf] at this))
          (fun _ _ => Finset.mem_univ _)
          (fun idx₁ _ idx₂ _ heq => by
            apply Subtype.ext
            have h1 : ∃ i : Fin d, C i = idx₁.1 := by by_contra hf; have := idx₁.2; simp [stT, cyclicBlockStar, hf] at this
            have h2 : ∃ i : Fin d, C i = idx₂.1 := by by_contra hf; have := idx₂.2; simp [stT, cyclicBlockStar, hf] at this
            rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq])
          (fun i _ => ⟨⟨C i, by simp [stT, cyclicBlockStar, show ∃ j : Fin d, C j = C i from ⟨i, rfl⟩]⟩,
            Finset.mem_univ _, hC (Classical.choose_spec (show ∃ j : Fin d, C j = C i from ⟨i, rfl⟩))⟩)
          (fun idx _ => by
            have h1 : ∃ i : Fin d, C i = idx.1 := by by_contra hf; have := idx.2; simp [stT, cyclicBlockStar, hf] at this
            have hse : cspec.starEnd stT idx = (s, ((), t + ((Classical.choose h1).1 : ZMod (2 * N + 1)))) := by
              have := cspec.starEnd_spec stT idx
              simp only [stT, cyclicBlockStar, dite_eq_left h1, Bool.not_not, Sum.inr.injEq] at this
              exact this.symm
            have hc_eq : C (Classical.choose h1) = idx.1 := Classical.choose_spec h1
            dsimp only [f, mkKind]
            exact congrArg val (hEK_ext _ _ hc_eq.symm (congrArg Prod.fst hse) rfl (congrArg Prod.snd hse)))
      rw [hbij_S] at hlo_st
      rw [hbij_T] at hhi_st
      omega
    -- `d ∣ N` implies `Nat.Coprime d (2 * N + 1)`!
    have hcop : Nat.Coprime d (2 * N + 1) := by
      obtain ⟨q, rfl⟩ := hNdvd
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd d (2 * (d * q) + 1) ∣ d := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd d (2 * (d * q) + 1) ∣ 2 * (d * q) + 1 := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd d (2 * (d * q) + 1) ∣ 2 * (d * q) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1 q) 2
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd3).mp hd2)
    exact cyclic_dvd_of_table hd hcop f hsum
  refine ⟨V, inferInstance, inferInstance, inferInstance, G,
    hCantor, hForest, hReg, hborel_all,
    fun s k => G.borelPerfect_subset_borelSide s (hborel_all k),
    fun k => ⟨fun hk => hdvd_of_clopenSide false k (G.clopenPerfect_subset_clopenSide false hk),
      hclopen_of_dvd k⟩,
    fun s k => ⟨hdvd_of_clopenSide s k,
      fun hdvd => G.clopenPerfect_subset_clopenSide s (hclopen_of_dvd k hdvd)⟩⟩

end Prop4
end Paper3
