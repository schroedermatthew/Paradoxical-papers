import Mathlib.Topology.Baire.CompleteMetrizable
import Paper3.BaireCellElim

/-!
# Paper 3, Appendix B.1 (Lemma B.1): Adding a charge-preserving matching without creating cycles

Proves density of `NoCyclesUpTo (n + 1)` by induction on `n ≥ 0` (`dense_noCyclesUpTo`) and
applies the Baire category theorem in `PresHomeo μA μB` to prove **Lemma B.1**
(`lemmaB1`), using the additive group version `lemmaB1_add_matching`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-- **Density of `NoCyclesUpTo n`** by induction on `n ≥ 1` (Appendix B.1). -/
theorem dense_noCyclesUpTo {X ι Γ : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] [AddCommGroup Γ]
    (_hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    (M : ι → NamedMatching X) (hFor : IsForestFamily M)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (hCA : IsCantor A.1) (hCB : IsCantor B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ)
    (hμA : μA.Filling) (hμB : μB.Filling) (_htot : μA.total = μB.total) (n : ℕ) :
    Dense {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB (n + 1) p} := by
  have : CompactSpace A.1 := isCompact_iff_compactSpace.mp A.2.isClosed.isCompact
  have : CompactSpace B.1 := isCompact_iff_compactSpace.mp B.2.isClosed.isCompact
  induction n with
  | zero =>
    have huniv : {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB 1 p} = Set.univ := by
      ext p; simp [noCyclesUpTo_one]
    rw [huniv]; exact dense_univ
  | succ m ih =>
    -- Goal: dense for length `≤ m + 2`, given dense for length `≤ m + 1`!
    rw [Metric.dense_iff]
    intro p₀ ε₀ hε₀
    -- Step 1: pick `f ∈ ball p₀ (ε₀ / 2)` with `NoCyclesUpTo (m + 1) f`!
    obtain ⟨f, hf_dist, hf_nc⟩ := Metric.dense_iff.mp ih p₀ (ε₀ / 2) (half_pos hε₀)
    -- Forbidden separation words `Forb`: nonempty reduced words of length `≤ m` not equal to single `none`!
    let Forb : Set (List (Option ι × Bool)) :=
      {w | w ≠ [] ∧ w.length ≤ m ∧ IsReduced w ∧ w ≠ [(none, false)] ∧ w ≠ [(none, true)]}
    have hForb_fin : Forb.Finite := (finite_words_len_le m).subset (fun w hw => hw.2.1)
    -- Step 2: pointwise separation for `f` at every `a : A.1`!
    have hpt_sep : ∀ (a : A.1), ∀ w ∈ Forb,
        ∀ (z : X), (z = a.1 ∨ z = (f.toHomeo a).1) →
          ∀ (hz : z ∈ (wordMap (extendM M A B hAB f.toHomeo) w).dom.1),
            ((wordMap (extendM M A B hAB f.toHomeo) w).equiv ⟨z, hz⟩).1 ≠ a.1 ∧
            ((wordMap (extendM M A B hAB f.toHomeo) w).equiv ⟨z, hz⟩).1 ≠ (f.toHomeo a).1 := by
      intro a w hw z hz hdom
      rcases hw with ⟨hwne, hwlen, hwred, hwn1, hwn2⟩
      constructor
      · intro hhit
        rcases hz with rfl | rfl
        · exact hf_nc w hwne (by omega) hwred a.1 hdom hhit
        · -- `w` maps `f a` to `a` (`|w| ≤ m`): try prepending `(none, false)`!
          cases w with
          | nil => exact hwne rfl
          | cons ℓ rest =>
            by_cases hℓ : ℓ = (none, true)
            · subst hℓ
              have hrest_ne : rest ≠ [] := fun h => hwn2 (by rw [h])
              have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB f.toHomeo) (none, true))
                (wordMap (extendM M A B hAB f.toHomeo) rest) (f.toHomeo a).1).mp hdom
              have hback : ((stepMap (extendM M A B hAB f.toHomeo) (none, true)).equiv ⟨(f.toHomeo a).1, h1.1⟩).1 = a.1 :=
                congrArg Subtype.val (f.toHomeo.left_inv a)
              have hdom_r : a.1 ∈ (wordMap (extendM M A B hAB f.toHomeo) rest).dom.1 := hback ▸ h1.2
              have hfix_r : ((wordMap (extendM M A B hAB f.toHomeo) rest).equiv ⟨a.1, hdom_r⟩).1 = a.1 := by
                have harg : (⟨((stepMap (extendM M A B hAB f.toHomeo) (none, true)).equiv ⟨(f.toHomeo a).1, h1.1⟩).1, h1.2⟩ :
                    (wordMap (extendM M A B hAB f.toHomeo) rest).dom.1) = ⟨a.1, hdom_r⟩ := Subtype.ext hback
                exact (congrArg (fun z => ((wordMap (extendM M A B hAB f.toHomeo) rest).equiv z).1) harg).symm.trans hhit
              have hred_r : IsReduced rest := isReduced_drop hwred 1
              exact hf_nc rest hrest_ne (by simp at hwlen; omega) hred_r a.1 hdom_r hfix_r
            · have hred' : IsReduced ((none, false) :: ℓ :: rest) := ⟨hℓ, hwred⟩
              have hdom' : a.1 ∈ (wordMap (extendM M A B hAB f.toHomeo) ((none, false) :: ℓ :: rest)).dom.1 :=
                (ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨a.2, hdom⟩
              have hfix' : ((wordMap (extendM M A B hAB f.toHomeo) ((none, false) :: ℓ :: rest)).equiv ⟨a.1, hdom'⟩).1 = a.1 := hhit
              exact hf_nc ((none, false) :: ℓ :: rest) (List.cons_ne_nil _ _) (by simp at hwlen ⊢; omega) hred' a.1 hdom' hfix'
      · intro hhit
        rcases hz with rfl | rfl
        · -- `w` maps `a` to `f a` (`|w| ≤ m`): try prepending `(none, true)`!
          cases w with
          | nil => exact hwne rfl
          | cons ℓ rest =>
            by_cases hℓ : ℓ = (none, false)
            · subst hℓ
              have hrest_ne : rest ≠ [] := fun h => hwn1 (by rw [h])
              have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB f.toHomeo) (none, false))
                (wordMap (extendM M A B hAB f.toHomeo) rest) a.1).mp hdom
              have hdom_r : (f.toHomeo a).1 ∈ (wordMap (extendM M A B hAB f.toHomeo) rest).dom.1 := h1.2
              have hfix_r : ((wordMap (extendM M A B hAB f.toHomeo) rest).equiv ⟨(f.toHomeo a).1, hdom_r⟩).1 = (f.toHomeo a).1 := hhit
              have hred_r : IsReduced rest := isReduced_drop hwred 1
              exact hf_nc rest hrest_ne (by simp at hwlen; omega) hred_r (f.toHomeo a).1 hdom_r hfix_r
            · have hred' : IsReduced ((none, true) :: ℓ :: rest) := ⟨hℓ, hwred⟩
              have hback : ((stepMap (extendM M A B hAB f.toHomeo) (none, true)).equiv ⟨(f.toHomeo a).1, (f.toHomeo a).2⟩).1 = a.1 :=
                congrArg Subtype.val (f.toHomeo.left_inv a)
              have hdom' : (f.toHomeo a).1 ∈ (wordMap (extendM M A B hAB f.toHomeo) ((none, true) :: ℓ :: rest)).dom.1 :=
                (ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨(f.toHomeo a).2, hback.symm ▸ hdom⟩
              have hfix' : ((wordMap (extendM M A B hAB f.toHomeo) ((none, true) :: ℓ :: rest)).equiv ⟨(f.toHomeo a).1, hdom'⟩).1 = (f.toHomeo a).1 := by
                have harg : (⟨((stepMap (extendM M A B hAB f.toHomeo) (none, true)).equiv ⟨(f.toHomeo a).1, (f.toHomeo a).2⟩).1,
                    hback.symm ▸ hdom⟩ : (wordMap (extendM M A B hAB f.toHomeo) (ℓ :: rest)).dom.1) = ⟨a.1, hdom⟩ :=
                  Subtype.ext hback
                exact (congrArg (fun z => ((wordMap (extendM M A B hAB f.toHomeo) (ℓ :: rest)).equiv z).1) harg).trans hhit
              exact hf_nc ((none, true) :: ℓ :: rest) (List.cons_ne_nil _ _) (by simp at hwlen ⊢; omega) hred' (f.toHomeo a).1 hdom' hfix'
        · exact hf_nc w hwne (by omega) hwred (f.toHomeo a).1 hdom hhit
    -- Step 3: For each `a : A.1`, find a clopen neighborhood `U_a ⊆ A.1` such that NO `w ∈ Forb`
    -- maps a point of `U_a ∪ f(U_a)` into `U_a ∪ f(U_a)`!
    let Kof (U : Set A.1) : Set X := Subtype.val '' U ∪ Subtype.val '' (f.toHomeo '' U)
    have hKof_clop : ∀ U : {S : Set A.1 // IsClopen S}, IsClopen (Kof U.1) := fun U =>
      have h1 : IsClopen (Subtype.val '' U.1) :=
        ⟨A.2.isClosed.isClosedMap_subtypeVal _ U.2.isClosed,
         A.2.isOpen.isOpenMap_subtypeVal _ U.2.isOpen⟩
      have h2 : IsClopen (Subtype.val '' (f.toHomeo '' U.1)) :=
        ⟨B.2.isClosed.isClosedMap_subtypeVal _ (f.toHomeo.isClosedMap _ U.2.isClosed),
         B.2.isOpen.isOpenMap_subtypeVal _ (f.toHomeo.isOpenMap _ U.2.isOpen)⟩
      h1.union h2
    have hex_nbhd : ∀ a : A.1, ∃ U : {S : Set A.1 // IsClopen S}, a ∈ U.1 ∧
        ∀ w ∈ Forb, ∀ z ∈ Kof U.1, ∀ (hz : z ∈ (wordMap (extendM M A B hAB f.toHomeo) w).dom.1),
          ((wordMap (extendM M A B hAB f.toHomeo) w).equiv ⟨z, hz⟩).1 ∉ Kof U.1 := fun a => by
      -- For each fixed `w ∈ Forb`, find a clopen `W_w ⊆ A.1` containing `a` that separates `Kof W_w`!
      have h1w : ∀ w ∈ Forb, ∃ W : {S : Set A.1 // IsClopen S}, a ∈ W.1 ∧
          ∀ z ∈ Kof W.1, ∀ (hz : z ∈ (wordMap (extendM M A B hAB f.toHomeo) w).dom.1),
            ((wordMap (extendM M A B hAB f.toHomeo) w).equiv ⟨z, hz⟩).1 ∉ Kof W.1 := fun w hw => by
        let φ := wordMap (extendM M A B hAB f.toHomeo) w
        -- Build open neighborhoods `O_A ⊆ A.1` of `a` and `O_B ⊆ B.1` of `f a`!
        have hsep_pt : ∀ (p : X), (p = a.1 ∨ p = (f.toHomeo a).1) →
            ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ ∃ T : Set X, IsOpen T ∧ a.1 ∈ T ∧
              ∃ T' : Set X, IsOpen T' ∧ (f.toHomeo a).1 ∈ T' ∧
              ∀ z ∈ O, ∀ (hz : z ∈ φ.dom.1), (φ.equiv ⟨z, hz⟩).1 ∉ T ∪ T' := fun p hp => by
          by_cases hdom : p ∈ φ.dom.1
          · have hne := hpt_sep a w hw p hp hdom
            let q := (φ.equiv ⟨p, hdom⟩).1
            obtain ⟨V1, T, hV1, hT, hqV1, haT, hd1⟩ := t2_separation hne.1
            obtain ⟨V2, T', hV2, hT', hqV2, hfaT', hd2⟩ := t2_separation hne.2
            have hopen_pre : IsOpen (φ.equiv ⁻¹' (Subtype.val ⁻¹' (V1 ∩ V2))) :=
              ((hV1.inter hV2).preimage continuous_subtypeVal).preimage φ.equiv.continuous
            let O : Set X := Subtype.val '' (φ.equiv ⁻¹' (Subtype.val ⁻¹' (V1 ∩ V2)))
            refine ⟨O, φ.dom.2.isOpen.isOpenMap_subtypeVal _ hopen_pre, ⟨⟨p, hdom⟩, ⟨hqV1, hqV2⟩, rfl⟩,
              T, hT, haT, T', hT', hfaT', fun z hzO hz => ?_⟩
            rcases hzO with ⟨⟨z', hz'⟩, ⟨h1, h2⟩, hzz'⟩
            dsimp at hzz'; subst hzz'
            rintro (hT_in | hT'_in)
            · exact Set.disjoint_left.mp hd1 h1 hT_in
            · exact Set.disjoint_left.mp hd2 h2 hT'_in
          · refine ⟨(φ.dom.1)ᶜ, φ.dom.2.isClosed.isOpen_compl, hdom, Set.univ, isOpen_univ, trivial,
              Set.univ, isOpen_univ, trivial, fun z hzO hz => (hzO hz).elim⟩
        obtain ⟨OA, hOA, haOA, TA1, hTA1, haTA1, TB1, hTB1, hfaTB1, hsepA⟩ := hsep_pt a.1 (Or.inl rfl)
        obtain ⟨OB, hOB, hfaOB, TA2, hTA2, haTA2, TB2, hTB2, hfaTB2, hsepB⟩ := hsep_pt (f.toHomeo a).1 (Or.inr rfl)
        let O_all : Set A.1 :=
          Subtype.val ⁻¹' (OA ∩ TA1 ∩ TA2) ∩ f.toHomeo ⁻¹' (Subtype.val ⁻¹' (OB ∩ TB1 ∩ TB2))
        have hOopen : IsOpen O_all :=
          (((hOA.inter hTA1).inter hTA2).preimage continuous_subtypeVal).inter
            ((((hOB.inter hTB1).inter hTB2).preimage continuous_subtypeVal).preimage f.toHomeo.continuous)
        have haO : a ∈ O_all := ⟨⟨⟨haOA, haTA1⟩, haTA2⟩, ⟨⟨hfaOB, hfaTB1⟩, hfaTB2⟩⟩
        obtain ⟨W, hWclop, haW, hWsub⟩ := hCA.clopenBasis.exists_subset_of_mem_open haO hOopen
        refine ⟨⟨W, hWclop⟩, haW, fun z hzK hz hfzK => ?_⟩
        have hfz_in : (φ.equiv ⟨z, hz⟩).1 ∈ (TA1 ∩ TA2) ∪ (TB1 ∩ TB2) := by
          rcases hfzK with ⟨a', ha'W, hEq⟩ | ⟨_, ⟨a', ha'W, rfl⟩, hEq⟩
          · left; rw [← hEq]; exact ⟨(hWsub ha'W).1.1.2, (hWsub ha'W).1.2⟩
          · right; rw [← hEq]; exact ⟨(hWsub ha'W).2.1.2, (hWsub ha'W).2.2⟩
        rcases hzK with ⟨a', ha'W, rfl⟩ | ⟨_, ⟨a', ha'W, rfl⟩, rfl⟩
        · have h1 := hsepA a'.1 (hWsub ha'W).1.1.1 hz
          exact h1 (hfz_in.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        · have h2 := hsepB (f.toHomeo a').1 (hWsub ha'W).2.1.1 hz
          exact h2 (hfz_in.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
      -- Intersect the sets `W_w` over the finite set `Forb`.
      let Ffin : Finset (List (Option ι × Bool)) := hForb_fin.toFinset
      let Wof (w : Ffin) : {S : Set A.1 // IsClopen S} :=
        Classical.choose (h1w w.1 (hForb_fin.mem_toFinset.mp w.2))
      have hWof (w : Ffin) := Classical.choose_spec (h1w w.1 (hForb_fin.mem_toFinset.mp w.2))
      let U : {S : Set A.1 // IsClopen S} :=
        ⟨⋂ w : Ffin, (Wof w).1, isClopen_iInter_of_finite fun w => (Wof w).2⟩
      refine ⟨U, Set.mem_iInter.mpr fun w => (hWof w).1, fun w hw z hzK hz hfzK => ?_⟩
      let wf : Ffin := ⟨w, hForb_fin.mem_toFinset.mpr hw⟩
      have hUsub : U.1 ⊆ (Wof wf).1 := Set.iInter_subset (fun w' => (Wof w').1) wf
      have hKsub : Kof U.1 ⊆ Kof (Wof wf).1 :=
        Set.union_subset_union (Set.image_mono hUsub) (Set.image_mono (Set.image_mono hUsub))
      exact (hWof wf).2 z (hKsub hzK) hz (hKsub hfzK)
    -- Step 4: Cover compact `A.1` by finitely many `U_a`, then disjointify into `U : Fin r → Clopen A.1`!
    have := hCA.compact
    obtain ⟨sA, hsA⟩ := isCompact_univ.elim_finite_subcover
      (fun a : A.1 => (Classical.choose (hex_nbhd a)).1)
      (fun a => (Classical.choose (hex_nbhd a)).2.isOpen)
      (fun a _ => Set.mem_iUnion.mpr ⟨a, (Classical.choose_spec (hex_nbhd a)).1⟩)
    let LA : List {S : Set A.1 // IsClopen S} := sA.toList.map fun a => Classical.choose (hex_nbhd a)
    obtain ⟨r, U, hUne, hUdisj, hUcov, hUfrom⟩ :=
      disjointify_clopen_list LA (fun _ _ => Set.subset_univ _) (fun a _ => by
        have h := hsA (Set.mem_univ a)
        simp only [Set.mem_iUnion] at h ⊢
        rcases h with ⟨a₀, ha₀s, ha_in⟩
        exact ⟨Classical.choose (hex_nbhd a₀),
          List.mem_map.mpr ⟨a₀, Finset.mem_toList.mpr ha₀s, rfl⟩, ha_in⟩)
    have hUsep : ∀ (k : Fin r), ∀ w ∈ Forb, ∀ z ∈ Kof (U k).1,
        ∀ (hz : z ∈ (wordMap (extendM M A B hAB f.toHomeo) w).dom.1),
        ((wordMap (extendM M A B hAB f.toHomeo) w).equiv ⟨z, hz⟩).1 ∉ Kof (U k).1 := by
      intro k w hw z hzK hz hfzK
      obtain ⟨W, hWL, hUW⟩ := hUfrom k
      obtain ⟨a₀, _, rfl⟩ := List.mem_map.mp hWL
      have hKsub : Kof (U k).1 ⊆ Kof (Classical.choose (hex_nbhd a₀)).1 :=
        Set.union_subset_union (Set.image_mono hUW) (Set.image_mono (Set.image_mono hUW))
      exact (Classical.choose_spec (hex_nbhd a₀)).2 w hw z (hKsub hzK) hz (hKsub hfzK)
    -- Step 5: Open neighborhood `W_open` of `f` where `dist · p₀ < ε₀`, `NoCyclesUpTo (m+1)`,
    -- AND all separation conditions for every `k : Fin r` and `w ∈ Forb` persist!
    let W_open : Set (PresHomeo μA μB) :=
      Metric.ball p₀ ε₀ ∩
      {p | NoCyclesUpTo M A B hAB μA μB (m + 1) p} ∩
      ⋂ k : Fin r, ⋂ w ∈ Forb, {p | ∀ z ∈ Kof (U k).1,
        ∀ (hz : z ∈ (wordMap (extendM M A B hAB p.toHomeo) w).dom.1),
          ((wordMap (extendM M A B hAB p.toHomeo) w).equiv ⟨z, hz⟩).1 ∉ Kof (U k).1}
    have hW_isOpen : IsOpen W_open := by
      refine (Metric.isOpen_ball.inter (isOpen_noCyclesUpTo M A B hAB μA μB (m + 1))).inter ?_
      exact isOpen_iInter_of_finite fun k => hForb_fin.isOpen_biInter fun w _ =>
        isOpen_no_word_in_set M A B hAB μA μB w (hKof_clop (U k))
    have hfW : f ∈ W_open := by
      refine ⟨⟨?_, hf_nc⟩, ?_⟩
      · exact hf_dist.trans (half_lt_self hε₀)
      · simp only [Set.mem_iInter]
        intro k w hw; exact hUsep k w hw
    obtain ⟨δ, hδ, hballW⟩ := Metric.isOpen_iff.mp hW_isOpen f hfW
    -- Step 6: Process the cells `U 0, ..., U (r - 1)` one at a time. Each step moves the map by
    -- less than `stepRadius`. After `t ≤ r` steps its distance from `f` is at most
    -- `t * stepRadius < δ`, so it still lies in `W_open`.
    let stepRadius : ℝ := δ / (r + 1 : ℝ)
    have hstepRadius : 0 < stepRadius := div_pos hδ (by positivity)
    -- One step: given `g ∈ W_open` with the same images of all `U j` as `f` and a cell
    -- `k : Fin r`, change `g` only on `U k`, by less than `stepRadius`, so that no nonempty
    -- reduced closed walk of length `≤ m + 2` uses a new edge (a letter `none`) at `U k`.
    have hcell_step : ∀ (g : PresHomeo μA μB) (hgW : g ∈ W_open)
        (hgImg : ∀ j : Fin r, g.toHomeo '' (U j).1 = f.toHomeo '' (U j).1) (k : Fin r),
        ∃ g' : PresHomeo μA μB,
          dist g' g < stepRadius ∧
          (∀ j : Fin r, g'.toHomeo '' (U j).1 = f.toHomeo '' (U j).1) ∧
          (∀ a : A.1, a ∉ (U k).1 → g'.toHomeo a = g.toHomeo a) ∧
          (∀ (w : List (Option ι × Bool)), w ≠ [] → w.length ≤ m + 2 → IsReduced w →
            ∀ (x : X) (hx : x ∈ (wordMap (extendM M A B hAB g'.toHomeo) w).dom.1),
              ((wordMap (extendM M A B hAB g'.toHomeo) w).equiv ⟨x, hx⟩).1 = x →
              ∀ (s_idx : ℕ) (hs : s_idx < w.length),
                let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (w.take s_idx)).equiv
                  ⟨x, ((wordMap_append_dom _ (w.take s_idx) (w.drop s_idx) x).mp
                    (by rwa [List.take_append_drop])).1⟩).1
                (∀ (ha : pos ∈ A.1), w[s_idx] = (none, false) → ⟨pos, ha⟩ ∉ (U k).1) ∧
                (∀ (hb : pos ∈ B.1), w[s_idx] = (none, true) → ⟨pos, hb⟩ ∉ f.toHomeo '' (U k).1)) := by
      intro g hgW hgImg k
      let Vk : {S : Set B.1 // IsClopen S} :=
        ⟨f.toHomeo '' (U k).1, ⟨f.toHomeo.isClosedMap _ (U k).2.isClosed, f.toHomeo.isOpenMap _ (U k).2.isOpen⟩⟩
      have hg_sep_k : ∀ w : List (Option ι × Bool),
          w ≠ [] → w.length ≤ m → IsReduced w → w ≠ [(none, false)] → w ≠ [(none, true)] →
          ∀ z ∈ Subtype.val '' (U k).1 ∪ Subtype.val '' Vk.1,
            ∀ (hz : z ∈ (wordMap (extendM M A B hAB g.toHomeo) w).dom.1),
              ((wordMap (extendM M A B hAB g.toHomeo) w).equiv ⟨z, hz⟩).1 ∉
                Subtype.val '' (U k).1 ∪ Subtype.val '' Vk.1 := fun w h1 h2 h3 h4 h5 =>
        Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hgW.2 k) w) ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨g', hg'_dist, hg'_Uk, hg'_out, hg'_elim⟩ :=
        dense_noCyclesUpTo_cellStep M A B hAB hCA hCB μA μB hμA hμB m (U k) (hUne k) Vk
          g (hgImg k) hgW.1.2 hg_sep_k hstepRadius
      refine ⟨g', hg'_dist, fun j => ?_, hg'_out, hg'_elim⟩
      by_cases hjk : j = k
      · subst hjk; exact hg'_Uk
      · rw [← hgImg j]
        ext b; simp only [Set.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, (hg'_out a (fun hk => Set.disjoint_left.mp (hUdisj hjk) ha hk)).symm⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, hg'_out a (fun hk => Set.disjoint_left.mp (hUdisj hjk) ha hk)⟩
    -- Step 7: By induction on `t ≤ r` there is a map `g` with `dist g f ≤ t * stepRadius` and the
    -- same images of all `U j` as `f`, such that no nonempty reduced closed walk of length
    -- `≤ m + 2` uses a new edge at `U j` for any `j < t`. The step from `t` to `t + 1` changes `g`
    -- only on `U t`. By `hcell_step` such a walk in the new map uses no new edge at `U t`. So all
    -- its edges were there before the step, and by the induction hypothesis it uses no new edge at
    -- `U j` for `j < t` either. The text says this with the last processed cell that contributes
    -- an edge.
    have hloop : ∀ (t : ℕ), t ≤ r →
        ∃ g : PresHomeo μA μB,
          dist g f ≤ (t : ℝ) * stepRadius ∧
          (∀ j : Fin r, g.toHomeo '' (U j).1 = f.toHomeo '' (U j).1) ∧
          (∀ (j : Fin r), j.1 < t →
            ∀ (w : List (Option ι × Bool)), w ≠ [] → w.length ≤ m + 2 → IsReduced w →
              ∀ (x : X) (hx : x ∈ (wordMap (extendM M A B hAB g.toHomeo) w).dom.1),
                ((wordMap (extendM M A B hAB g.toHomeo) w).equiv ⟨x, hx⟩).1 = x →
                ∀ (s_idx : ℕ) (hs : s_idx < w.length),
                  let pos := ((wordMap (extendM M A B hAB g.toHomeo) (w.take s_idx)).equiv
                    ⟨x, ((wordMap_append_dom _ (w.take s_idx) (w.drop s_idx) x).mp
                      (by rwa [List.take_append_drop])).1⟩).1
                  (∀ (ha : pos ∈ A.1), w[s_idx] = (none, false) → ⟨pos, ha⟩ ∉ (U j).1) ∧
                  (∀ (hb : pos ∈ B.1), w[s_idx] = (none, true) → ⟨pos, hb⟩ ∉ f.toHomeo '' (U j).1)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨f, by simp, fun _ => rfl, fun j hj => by omega⟩
      | succ t ih =>
        intro ht
        obtain ⟨g, hg_dist, hg_img, hg_elim⟩ := ih (Nat.le_of_succ_le ht)
        have hg_lt_δ : dist g f < δ := by
          have h1 : (t : ℝ) < (r + 1 : ℝ) := by exact_mod_cast (show t < r + 1 by omega)
          calc dist g f ≤ (t : ℝ) * (δ / (r + 1 : ℝ)) := hg_dist
            _ < (r + 1 : ℝ) * (δ / (r + 1 : ℝ)) :=
                mul_lt_mul_of_pos_right h1 (div_pos hδ (by positivity))
            _ = δ := mul_div_cancel₀ δ (by positivity)
        have hgW : g ∈ W_open := hballW hg_lt_δ
        let kt : Fin r := ⟨t, ht⟩
        obtain ⟨g', hg'_dist, hg'_img, hg'_out, hg'_elim_t⟩ := hcell_step g hgW hg_img kt
        refine ⟨g', ?_, hg'_img, fun j hj w hwne hwlen hwred x hx hfix s_idx hs => ?_⟩
        · calc dist g' f ≤ dist g' g + dist g f := dist_triangle g' g f
            _ ≤ stepRadius + (t : ℝ) * stepRadius := add_le_add hg'_dist.le hg_dist
            _ = ((t + 1 : ℕ) : ℝ) * stepRadius := by push_cast; ring
        · by_cases hjt : j = kt
          · subst hjt; exact hg'_elim_t w hwne hwlen hwred x hx hfix s_idx hs
          · have hjlt : j.1 < t := by have : j.1 ≠ t := fun h => hjt (Fin.ext h); omega
            -- Since `w` is a closed walk `≤ m + 2` in `g'`, by `hg'_elim_t` it uses NO edge of `U kt`!
            -- Therefore it is the EXACT SAME closed walk in `g`, contradicting `hg_elim j hjlt`!
            have hagree : ∀ (i_s : ℕ) (hi_s : i_s < w.length),
                let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (w.take i_s)).equiv
                  ⟨x, ((wordMap_append_dom _ (w.take i_s) (w.drop i_s) x).mp
                    (by rwa [List.take_append_drop])).1⟩).1
                (∀ (ha : pos ∈ A.1), w[i_s] = (none, false) → ⟨pos, ha⟩ ∈ (U kt).1ᶜ) ∧
                (∀ (hb : pos ∈ B.1), w[i_s] = (none, true) → g'.toHomeo.symm ⟨pos, hb⟩ ∈ (U kt).1ᶜ) := fun i_s hi_s => by
              have h := hg'_elim_t w hwne hwlen hwred x hx hfix i_s hi_s
              refine ⟨h.1, fun hb hEq hmem => h.2 hb hEq (hg'_img kt ▸ ⟨_, hmem, g'.toHomeo.apply_symm_apply _⟩)⟩
            obtain ⟨hx_g, hx_eq⟩ := wordMap_congr_extendM M A B hAB (S := (U kt).1ᶜ)
              (fun a ha => hg'_out a ha) w hx hagree
            have hx_s : x ∈ (wordMap (extendM M A B hAB g'.toHomeo) (w.take s_idx)).dom.1 :=
              ((wordMap_append_dom _ (w.take s_idx) (w.drop s_idx) x).mp (by rwa [List.take_append_drop])).1
            have hcast_wm : ∀ (u₁ u₂ : List (Option ι × Bool)) (hu : u₁ = u₂)
                (h1 : x ∈ (wordMap (extendM M A B hAB g'.toHomeo) u₁).dom.1)
                (h2 : x ∈ (wordMap (extendM M A B hAB g'.toHomeo) u₂).dom.1),
                ((wordMap (extendM M A B hAB g'.toHomeo) u₁).equiv ⟨x, h1⟩).1 =
                ((wordMap (extendM M A B hAB g'.toHomeo) u₂).equiv ⟨x, h2⟩).1 := by
              rintro _ _ rfl _ _; rfl
            have hsub_agree : ∀ (i_s : ℕ) (hi_s : i_s < (w.take s_idx).length),
                let pos := ((wordMap (extendM M A B hAB g'.toHomeo) ((w.take s_idx).take i_s)).equiv
                  ⟨x, ((wordMap_append_dom _ ((w.take s_idx).take i_s) ((w.take s_idx).drop i_s) x).mp
                    (by rw [List.take_append_drop]; exact hx_s)).1⟩).1
                (∀ (ha : pos ∈ A.1), (w.take s_idx)[i_s] = (none, false) → ⟨pos, ha⟩ ∈ (U kt).1ᶜ) ∧
                (∀ (hb : pos ∈ B.1), (w.take s_idx)[i_s] = (none, true) → g'.toHomeo.symm ⟨pos, hb⟩ ∈ (U kt).1ᶜ) := by
              intro i_s hi_s
              have hilt : i_s < s_idx := by rw [List.length_take_of_le hs.le] at hi_s; exact hi_s
              have h := hagree i_s (hilt.trans hs)
              have ht1 : (w.take s_idx).take i_s = w.take i_s := by rw [List.take_take, Nat.min_eq_left hilt.le]
              have hg1 : (w.take s_idx)[i_s] = w[i_s]'(hilt.trans hs) := List.getElem_take
              have hpos_eq :
                  ((wordMap (extendM M A B hAB g'.toHomeo) ((w.take s_idx).take i_s)).equiv
                    ⟨x, ((wordMap_append_dom _ ((w.take s_idx).take i_s) ((w.take s_idx).drop i_s) x).mp
                      (by rw [List.take_append_drop]; exact hx_s)).1⟩).1 =
                  ((wordMap (extendM M A B hAB g'.toHomeo) (w.take i_s)).equiv
                    ⟨x, ((wordMap_append_dom _ (w.take i_s) (w.drop i_s) x).mp
                      (by rwa [List.take_append_drop])).1⟩).1 := hcast_wm _ _ ht1 _ _
              refine ⟨fun ha' hEq => ?_, fun hb' hEq => ?_⟩
              · have ha'' : _ ∈ A.1 := Eq.mp (congrArg (· ∈ A.1) hpos_eq) ha'
                have h1 := h.1 ha'' (hg1.symm.trans hEq)
                rwa [show (⟨_, ha''⟩ : A.1) = ⟨_, ha'⟩ from Subtype.ext hpos_eq.symm] at h1
              · have hb'' : _ ∈ B.1 := Eq.mp (congrArg (· ∈ B.1) hpos_eq) hb'
                have h2 := h.2 hb'' (hg1.symm.trans hEq)
                rwa [show (⟨_, hb''⟩ : B.1) = ⟨_, hb'⟩ from Subtype.ext hpos_eq.symm] at h2
            obtain ⟨hdom_s, heq_s⟩ := wordMap_congr_extendM M A B hAB (S := (U kt).1ᶜ)
              (fun a ha => hg'_out a ha) (w.take s_idx) hx_s hsub_agree
            have helim_g := hg_elim j hjlt w hwne hwlen hwred x hx_g (hx_eq.trans hfix) s_idx hs
            refine ⟨fun ha hEq => ?_, fun hb hEq => ?_⟩
            · have ha'' : _ ∈ A.1 := Eq.mp (congrArg (· ∈ A.1) heq_s.symm) ha
              have h1 := helim_g.1 ha'' hEq
              rwa [show (⟨_, ha''⟩ : A.1) = ⟨_, ha⟩ from Subtype.ext heq_s] at h1
            · have hb'' : _ ∈ B.1 := Eq.mp (congrArg (· ∈ B.1) heq_s.symm) hb
              have h2 := helim_g.2 hb'' hEq
              rwa [show (⟨_, hb''⟩ : B.1) = ⟨_, hb⟩ from Subtype.ext heq_s] at h2
    -- Step 8: Take `g_fin` from `hloop r le_rfl`: it lies in `Metric.ball p₀ ε₀` and satisfies `NoCyclesUpTo (m + 2)`!
    obtain ⟨g_fin, hg_dist, hg_img, hg_elim⟩ := hloop r le_rfl
    have hg_lt_δ : dist g_fin f < δ := by
      have h1 : (r : ℝ) < (r + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_self r
      calc dist g_fin f ≤ (r : ℝ) * (δ / (r + 1 : ℝ)) := hg_dist
        _ < (r + 1 : ℝ) * (δ / (r + 1 : ℝ)) := mul_lt_mul_of_pos_right h1 (div_pos hδ (by positivity))
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hgW : g_fin ∈ W_open := hballW hg_lt_δ
    refine ⟨g_fin, hgW.1.1, ?_⟩
    intro w hwne hwlen hwred x hx hfix
    -- Every step of `w` avoids EVERY `U j` (`j : Fin r`), which cover ALL of `A`!
    -- Therefore `w` uses NO `none` letter at all — every letter is `some i`, contradicting `hFor : IsForestFamily M`!
    have hno_none : ∀ (s_idx : ℕ) (hs : s_idx < w.length), (w[s_idx]).1 ≠ none := by
      intro s_idx hs hnone
      let pos := ((wordMap (extendM M A B hAB g_fin.toHomeo) (w.take s_idx)).equiv
        ⟨x, ((wordMap_append_dom _ (w.take s_idx) (w.drop s_idx) x).mp
          (by rwa [List.take_append_drop])).1⟩).1
      have hdrop_dom : pos ∈ (wordMap (extendM M A B hAB g_fin.toHomeo) (w.drop s_idx)).dom.1 :=
        ((wordMap_append_dom _ (w.take s_idx) (w.drop s_idx) x).mp (by rwa [List.take_append_drop])).2
      have hdrop_cons : w.drop s_idx = w[s_idx] :: w.drop (s_idx + 1) := List.drop_eq_getElem_cons hs
      have hstep_dom : pos ∈ (stepMap (extendM M A B hAB g_fin.toHomeo) w[s_idx]).dom.1 :=
        ((ClopenPartialMap.mem_trans_dom _ _ _).mp (hdrop_cons ▸ hdrop_dom)).1
      rcases hℓ : w[s_idx] with ⟨o, b⟩
      rw [hℓ] at hnone hstep_dom; dsimp at hnone; subst hnone
      cases b with
      | false =>
        have ha : pos ∈ A.1 := hstep_dom
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [hUcov]; trivial : (⟨pos, ha⟩ : A.1) ∈ ⋃ j, (U j).1)
        exact (hg_elim j j.2 w hwne hwlen hwred x hx hfix s_idx hs).1 ha hℓ hj
      | true =>
        have hb : pos ∈ B.1 := hstep_dom
        let a := f.toHomeo.symm ⟨pos, hb⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [hUcov]; trivial : a ∈ ⋃ j, (U j).1)
        have hmemB : (⟨pos, hb⟩ : B.1) ∈ f.toHomeo '' (U j).1 := ⟨a, hj, f.toHomeo.apply_symm_apply _⟩
        exact (hg_elim j j.2 w hwne hwlen hwred x hx hfix s_idx hs).2 hb hℓ hmemB
    -- Pull `w` back to a word `w_old : List (ι × Bool)` in `M`!
    have hpull : ∀ (u : List (Option ι × Bool)), (∀ (s_idx : ℕ) (hs : s_idx < u.length), (u[s_idx]).1 ≠ none) →
        ∃ u_old : List (ι × Bool),
          u = u_old.map (fun ℓ => (some ℓ.1, ℓ.2)) ∧
          (IsReduced u → IsReduced u_old) ∧
          (∀ (y : X) (hy : y ∈ (wordMap (extendM M A B hAB g_fin.toHomeo) u).dom.1),
            ∃ hy' : y ∈ (wordMap M u_old).dom.1,
              ((wordMap M u_old).equiv ⟨y, hy'⟩).1 =
                ((wordMap (extendM M A B hAB g_fin.toHomeo) u).equiv ⟨y, hy⟩).1) := by
      intro u
      induction u with
      | nil =>
        intro _; exact ⟨[], rfl, fun _ => trivial, fun y _ => ⟨trivial, rfl⟩⟩
      | cons ℓ rest ih =>
        intro hall
        have h0 := hall 0 (Nat.zero_lt_succ _)
        rcases ℓ with ⟨_ | i, b⟩
        · exact (h0 rfl).elim
        · obtain ⟨r_old, hreq, hrred, hreval⟩ := ih (fun k hk => hall (k + 1) (Nat.succ_lt_succ hk))
          refine ⟨(i, b) :: r_old, by simp [hreq], ?_, ?_⟩
          · intro hred_c
            cases r_old with
            | nil => trivial
            | cons ℓ' r' =>
              have hred_r := hrred (isReduced_drop hred_c 1)
              rw [hreq] at hred_c
              refine ⟨?_, hred_r⟩
              intro heq
              exact hred_c.1 (by simp [invLetter, heq])
          · intro y hy
            have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g_fin.toHomeo) (some i, b))
              (wordMap (extendM M A B hAB g_fin.toHomeo) rest) y).mp hy
            obtain ⟨hy_r, hyeq_r⟩ := hreval _ h1.2
            exact ⟨(ClopenPartialMap.mem_trans_dom (stepMap M (i, b)) (wordMap M r_old) y).mpr ⟨h1.1, hy_r⟩, hyeq_r⟩
    obtain ⟨w_old, hw_map, hw_red_old, hw_eval_old⟩ := hpull w hno_none
    have hw_old_ne : w_old ≠ [] := fun h => hwne (by rw [hw_map, h]; rfl)
    obtain ⟨hx_old, hx_old_eq⟩ := hw_eval_old x hx
    exact hFor w_old hw_old_ne (hw_red_old hwred) x hx_old (hx_old_eq.trans hfix)

/-- **Appendix B.1 (Lemma B.1)**: Suppose a forest on a compact zero-dimensional metrizable space
`X` is presented by finitely many named clopen matchings `M : ι → NamedMatching X`. Let `A, B` be
disjoint nonempty Cantor clopens with filling charges `μA, μB` of equal total. Then there exists
a charge-preserving homeomorphism `f : A.1 ≃ₜ B.1` whose addition as a new matching keeps the
graph a forest (counting parallel edges as length-2 cycles). -/
theorem lemmaB1_add_matching {X ι Γ : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Fintype ι] [AddCommGroup Γ]
    (hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    (M : ι → NamedMatching X) (hFor : IsForestFamily M)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (hCA : IsCantor A.1) (hCB : IsCantor B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ)
    (hμA : μA.Filling) (hμB : μB.Filling) (htot : μA.total = μB.total) :
    ∃ f : A.1 ≃ₜ B.1, μA.Preserves μB f ∧ IsForestFamily (extendM M A B hAB f) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : CompactSpace A.1 := isCompact_iff_compactSpace.mp A.2.isClosed.isCompact
  have : CompactSpace B.1 := isCompact_iff_compactSpace.mp B.2.isClosed.isCompact
  have : CompleteSpace (PresHomeo μA μB) := completeSpace_presHomeo μA μB
  have hopen : ∀ n : ℕ, IsOpen {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB (n + 1) p} :=
    fun n => isOpen_noCyclesUpTo M A B hAB μA μB (n + 1)
  have hdense : ∀ n : ℕ, Dense {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB (n + 1) p} :=
    fun n => dense_noCyclesUpTo hBasis M hFor A B hAB hCA hCB μA μB hμA hμB htot n
  have hInter_dense : Dense (⋂ n : ℕ, {p : PresHomeo μA μB | NoCyclesUpTo M A B hAB μA μB (n + 1) p}) :=
    dense_iInter_of_isOpen_nat hopen hdense
  -- By Rule 2, `PresHomeo μA μB` is nonempty!
  obtain ⟨f₀, hf₀⟩ := Filling.exists_presHomeo hCA hCB hμA hμB htot
  have : Nonempty (PresHomeo μA μB) := ⟨PresHomeo.ofHomeo f₀ hf₀⟩
  obtain ⟨p, hp⟩ := hInter_dense.nonempty
  refine ⟨p.toHomeo, p.preserves, fun w hwne hwred x hx => ?_⟩
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hwne
  have hpn : NoCyclesUpTo M A B hAB μA μB ((w.length - 1) + 1) p := Set.mem_iInter.mp hp (w.length - 1)
  exact hpn w hwne (by omega) hwred x hx

/-- Lemma B.1 for the countable rational vector space of Appendix B.
The proof uses only the additive group of the charge values. -/
theorem lemmaB1 {X ι Γ : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Fintype ι] [AddCommGroup Γ] [Countable Γ] [Module ℚ Γ]
    (hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    (M : ι → NamedMatching X) (hFor : IsForestFamily M)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (hCA : IsCantor A.1) (hCB : IsCantor B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ)
    (hμA : μA.Filling) (hμB : μB.Filling) (htot : μA.total = μB.total) :
    ∃ f : A.1 ≃ₜ B.1, μA.Preserves μB f ∧ IsForestFamily (extendM M A B hAB f) :=
  lemmaB1_add_matching hBasis M hFor A B hAB hCA hCB μA μB hμA hμB htot

end BaireCompletion
end Paper3
