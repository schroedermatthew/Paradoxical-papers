import Paper3.BaireCellPatch

/-!
# Paper 3, Appendix B.1: Eliminating short cycles through a reconnected cell

Proves `dense_noCyclesUpTo_cellStep`: the patched map `g'` from `dense_noCyclesUpTo_cellPatch`
admits no nonempty reduced closed walk of length `≤ m + 2` traversing any `none`-edge inside
`Uk ↔ Vk`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-- Single cell-replacement step for `dense_noCyclesUpTo` (Appendix B.1): modifies `g` ONLY on
`Uk` by `< stepRadius`, keeping `g' '' Uk = Vk`, so that no nonempty reduced closed walk of
length `≤ m + 2` in `extendM M A B hAB g'` traverses any `none`-edge inside `Uk ↔ Vk`. -/
theorem dense_noCyclesUpTo_cellStep {X ι Γ : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] [AddCommGroup Γ]
    (M : ι → NamedMatching X)
    (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    [CompactSpace A.1] [CompactSpace B.1]
    (hCA : IsCantor A.1) (hCB : IsCantor B.1)
    (μA : ClopenCharge A.1 Γ) (μB : ClopenCharge B.1 Γ)
    (hμA : μA.Filling) (hμB : μB.Filling)
    (m : ℕ) (Uk : {S : Set A.1 // IsClopen S}) (hUkne : Uk.1.Nonempty)
    (Vk : {S : Set B.1 // IsClopen S})
    (g : PresHomeo μA μB) (hgUk : g.toHomeo '' Uk.1 = Vk.1)
    (hg_nc : NoCyclesUpTo M A B hAB μA μB (m + 1) g)
    (hg_sep : ∀ w : List (Option ι × Bool),
      w ≠ [] → w.length ≤ m → IsReduced w → w ≠ [(none, false)] → w ≠ [(none, true)] →
      ∀ z ∈ Subtype.val '' Uk.1 ∪ Subtype.val '' Vk.1,
        ∀ (hz : z ∈ (wordMap (extendM M A B hAB g.toHomeo) w).dom.1),
          ((wordMap (extendM M A B hAB g.toHomeo) w).equiv ⟨z, hz⟩).1 ∉
            Subtype.val '' Uk.1 ∪ Subtype.val '' Vk.1)
    {stepRadius : ℝ} (hstepRadius : 0 < stepRadius) :
    ∃ g' : PresHomeo μA μB,
      dist g' g < stepRadius ∧
      g'.toHomeo '' Uk.1 = Vk.1 ∧
      (∀ a : A.1, a ∉ Uk.1 → g'.toHomeo a = g.toHomeo a) ∧
      (∀ (w : List (Option ι × Bool)), w ≠ [] → w.length ≤ m + 2 → IsReduced w →
        ∀ (x : X) (hx : x ∈ (wordMap (extendM M A B hAB g'.toHomeo) w).dom.1),
          ((wordMap (extendM M A B hAB g'.toHomeo) w).equiv ⟨x, hx⟩).1 = x →
          ∀ (s_idx : ℕ) (hs : s_idx < w.length),
            let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (w.take s_idx)).equiv
              ⟨x, ((wordMap_append_dom _ (w.take s_idx) (w.drop s_idx) x).mp
                (by rwa [List.take_append_drop])).1⟩).1
            (∀ (ha : pos ∈ A.1), w[s_idx] = (none, false) → ⟨pos, ha⟩ ∉ Uk.1) ∧
            (∀ (hb : pos ∈ B.1), w[s_idx] = (none, true) → ⟨pos, hb⟩ ∉ Vk.1)) := by
  obtain ⟨g', hg'_dist, hg'_Uk, hg'_out, hg'_av⟩ :=
    dense_noCyclesUpTo_cellPatch M A B hAB hCA hCB μA μB hμA hμB m Uk hUkne Vk g hgUk hstepRadius
  let Mdel := deleteCellM M A B hAB g.toHomeo Uk
  refine ⟨g', hg'_dist, hg'_Uk, hg'_out, ?_⟩
  -- Clean helper: no cyclically reduced closed walk `≤ m + 2` in `g'` starts with `(none, false)` in `Uk`!
  have helim_cyc_fwd : ∀ (wc : List (Option ι × Bool)) (hwcne : wc ≠ []),
      wc.length ≤ m + 2 → IsReduced wc →
      (∀ a b, wc.head? = some a → wc.getLast? = some b → a ≠ invLetter b) →
      ∀ (xc : X) (hxc : xc ∈ (wordMap (extendM M A B hAB g'.toHomeo) wc).dom.1),
        ((wordMap (extendM M A B hAB g'.toHomeo) wc).equiv ⟨xc, hxc⟩).1 = xc →
        ∀ (ha : xc ∈ A.1), wc[0]'(List.length_pos_of_ne_nil hwcne) = (none, false) →
        ⟨xc, ha⟩ ∉ Uk.1 := by
    intro wc hwcne hwclen hwcred hwccyc xc hxc hxcfix ha hwc0 hmemUk
    cases wc with
    | nil => exact hwcne rfl
    | cons ℓ0 tail =>
      have hℓ0 : ℓ0 = (none, false) := hwc0
      subst hℓ0
      have htail_ne : tail ≠ [] := by
        intro hemp; subst hemp
        exact noCyclesUpTo_one M A B hAB μA μB g' [(none, false)] (by simp) (by simp) trivial xc hxc hxcfix
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g'.toHomeo) (none, false))
        (wordMap (extendM M A B hAB g'.toHomeo) tail) xc).mp hxc
      let y0 : B.1 := g'.toHomeo ⟨xc, ha⟩
      have hy0V : y0 ∈ Vk.1 := hg'_Uk ▸ ⟨⟨xc, ha⟩, hmemUk, rfl⟩
      have hy0_dom : y0.1 ∈ (wordMap (extendM M A B hAB g'.toHomeo) tail).dom.1 := h1.2
      have hy0_end : ((wordMap (extendM M A B hAB g'.toHomeo) tail).equiv ⟨y0.1, hy0_dom⟩).1 = xc := hxcfix
      have htail_red : IsReduced tail := isReduced_drop hwcred 1
      have htail_len : tail.length ≤ m + 1 := by simp at hwclen; omega
      let usesUk (t : ℕ) (ht : t < tail.length) : Prop :=
        let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take t)).equiv
          ⟨y0.1, ((wordMap_append_dom _ (tail.take t) (tail.drop t) y0.1).mp
            (by rwa [List.take_append_drop])).1⟩).1
        (∃ ha' : pos ∈ A.1, tail[t] = (none, false) ∧ ⟨pos, ha'⟩ ∈ Uk.1) ∨
        (∃ hb' : pos ∈ B.1, tail[t] = (none, true) ∧ ⟨pos, hb'⟩ ∈ Vk.1)
      by_cases hhit : ∃ t : Fin tail.length, usesUk t.1 t.2
      · let S_hit : Finset (Fin tail.length) := Finset.univ.filter fun t => usesUk t.1 t.2
        have hSne : S_hit.Nonempty := by
          obtain ⟨t, ht⟩ := hhit; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        let tmin : Fin tail.length := S_hit.min' hSne
        have htmin_uses : usesUk tmin.1 tmin.2 := (Finset.mem_filter.mp (Finset.min'_mem S_hit hSne)).2
        have htmin_le : ∀ (j : ℕ) (hj : j < tmin.1), ¬ usesUk j (hj.trans tmin.2) := fun j hj hju => by
          have hmem : (⟨j, hj.trans tmin.2⟩ : Fin tail.length) ∈ S_hit :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju⟩
          have hle : tmin.1 ≤ j := Finset.min'_le S_hit ⟨j, hj.trans tmin.2⟩ hmem
          omega
        have htmin_pos : 0 < tmin.1 := by
          by_contra h0
          have ht0 : tmin.1 = 0 := by omega
          rcases htmin_uses with ⟨ha', hEq, _⟩ | ⟨_, hEq, _⟩
          · have hpos0 : ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take tmin.1)).equiv
                ⟨y0.1, ((wordMap_append_dom _ (tail.take tmin.1) (tail.drop tmin.1) y0.1).mp
                  (by rwa [List.take_append_drop])).1⟩).1 = y0.1 :=
              wordMap_cast (extendM M A B hAB g'.toHomeo) (v := []) (by simp [ht0]) _ trivial
            exact Set.disjoint_left.mp hAB (hpos0 ▸ ha') y0.2
          · cases tail with
            | nil => exact htail_ne rfl
            | cons ℓ1 tail' =>
              have h1' : ℓ1 = (none, true) := by simpa [ht0] using hEq
              exact hwcred.1 h1'
        have htmin_lt : tmin.1 + 1 < tail.length := by
          by_contra hge
          have htlast : tmin.1 = tail.length - 1 := by have := tmin.2; omega
          have hlast_letter : tail.getLast htail_ne = tail[tmin.1]'tmin.2 := by
            rw [List.getLast_eq_getElem]; congr 1; exact htlast.symm
          rcases htmin_uses with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩
          · have hsplit : tail = tail.take tmin.1 ++ [tail[tmin.1]'tmin.2] := by
              have h1 := (List.dropLast_append_getLast htail_ne).symm
              rw [List.dropLast_eq_take, hlast_letter, ← htlast] at h1
              exact h1
            have hy_split_dom : y0.1 ∈ (wordMap (extendM M A B hAB g'.toHomeo)
                (tail.take tmin.1 ++ [tail[tmin.1]'tmin.2])).dom.1 := hsplit ▸ hy0_dom
            have hy_split := (wordMap_append_dom (extendM M A B hAB g'.toHomeo) (tail.take tmin.1)
              [tail[tmin.1]'tmin.2] y0.1).mp hy_split_dom
            have hstep_end : ((wordMap (extendM M A B hAB g'.toHomeo) [tail[tmin.1]'tmin.2]).equiv
                ⟨_, hy_split.2⟩).1 = xc := by
              rw [← wordMap_append_apply _ _ _ hy_split_dom]
              exact (wordMap_cast _ hsplit.symm hy_split_dom hy0_dom).trans hy0_end
            have h1' := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g'.toHomeo) (tail[tmin.1]'tmin.2))
              (ClopenPartialMap.refl X) _).mp hy_split.2
            have hdom_nf : ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take tmin.1)).equiv
                ⟨y0.1, hy_split.1⟩).1 ∈ (stepMap (extendM M A B hAB g'.toHomeo) (none, false)).dom.1 :=
              hEq ▸ h1'.1
            have hrng : ((stepMap (extendM M A B hAB g'.toHomeo) (tail[tmin.1]'tmin.2)).equiv ⟨_, h1'.1⟩).1 ∈ B.1 := by
              rw [stepMap_cast _ hEq h1'.1 hdom_nf]
              exact ((stepMap (extendM M A B hAB g'.toHomeo) (none, false)).equiv ⟨_, hdom_nf⟩).2
            exact Set.disjoint_left.mp hAB ha (hstep_end ▸ hrng)
          · have hhead : ((none, false) :: tail).head? = some (none, false) := rfl
            have hlast : ((none, false) :: tail).getLast? = some (none, true) := by
              have hcons : ((none, false) :: tail).getLast? = tail.getLast? := by
                cases tail with
                | nil => exact (htail_ne rfl).elim
                | cons _ _ => simp
              rw [hcons, List.getLast?_eq_some_getLast htail_ne, hlast_letter, hEq]
            exact hwccyc (none, false) (none, true) hhead hlast rfl
        let arc := tail.take tmin.1
        have harc_len : arc.length = tmin.1 := List.length_take_of_le tmin.2.le
        have harc_ne : arc ≠ [] := by intro h; rw [h] at harc_len; simp at harc_len; omega
        have harc_red : IsReduced arc := isReduced_take htail_red tmin.1
        have harc_dom_g' : y0.1 ∈ (wordMap (extendM M A B hAB g'.toHomeo) arc).dom.1 :=
          ((wordMap_append_dom _ (tail.take tmin.1) (tail.drop tmin.1) y0.1).mp
            (by rwa [List.take_append_drop])).1
        have harc_avoid : ∀ (j : ℕ) (hj : j < arc.length),
            let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (arc.take j)).equiv
              ⟨y0.1, ((wordMap_append_dom _ (arc.take j) (arc.drop j) y0.1).mp
                (by rw [List.take_append_drop]; exact harc_dom_g')).1⟩).1
            (∀ (ha' : pos ∈ A.1), arc[j] = (none, false) → ⟨pos, ha'⟩ ∉ Uk.1) ∧
            (∀ (hb' : pos ∈ B.1), arc[j] = (none, true) → ⟨pos, hb'⟩ ∉ Vk.1) := by
          intro j hj
          have hjlt : j < tmin.1 := by omega
          have hnot := htmin_le j hjlt
          have htake_eq : arc.take j = tail.take j := by
            dsimp [arc]; rw [List.take_take, Nat.min_eq_left hjlt.le]
          have hget_eq : arc[j] = tail[j]'(hjlt.trans tmin.2) := List.getElem_take
          have hpos_eq :
              ((wordMap (extendM M A B hAB g'.toHomeo) (arc.take j)).equiv
                ⟨y0.1, ((wordMap_append_dom _ (arc.take j) (arc.drop j) y0.1).mp
                  (by rw [List.take_append_drop]; exact harc_dom_g')).1⟩).1 =
              ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take j)).equiv
                ⟨y0.1, ((wordMap_append_dom _ (tail.take j) (tail.drop j) y0.1).mp
                  (by rwa [List.take_append_drop])).1⟩).1 := wordMap_cast _ htake_eq _ _
          constructor
          · intro ha' hEq hmem
            apply hnot; left
            have ha'' : _ ∈ A.1 := Eq.mp (congrArg (· ∈ A.1) hpos_eq) ha'
            refine ⟨ha'', hget_eq.symm.trans hEq, ?_⟩
            rwa [show (⟨_, ha''⟩ : A.1) = ⟨_, ha'⟩ from Subtype.ext hpos_eq.symm]
          · intro hb' hEq hmem
            apply hnot; right
            have hb'' : _ ∈ B.1 := Eq.mp (congrArg (· ∈ B.1) hpos_eq) hb'
            refine ⟨hb'', hget_eq.symm.trans hEq, ?_⟩
            rwa [show (⟨_, hb''⟩ : B.1) = ⟨_, hb'⟩ from Subtype.ext hpos_eq.symm]
        have harc_agree : ∀ (j : ℕ) (hj : j < arc.length),
            let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (arc.take j)).equiv
              ⟨y0.1, ((wordMap_append_dom _ (arc.take j) (arc.drop j) y0.1).mp
                (by rw [List.take_append_drop]; exact harc_dom_g')).1⟩).1
            (∀ (ha' : pos ∈ A.1), arc[j] = (none, false) → ⟨pos, ha'⟩ ∈ Uk.1ᶜ) ∧
            (∀ (hb' : pos ∈ B.1), arc[j] = (none, true) → g'.toHomeo.symm ⟨pos, hb'⟩ ∈ Uk.1ᶜ) := fun j hj => by
          have h := harc_avoid j hj
          refine ⟨h.1, fun hb' hEq hmem => h.2 hb' hEq (hg'_Uk ▸ ⟨_, hmem, g'.toHomeo.apply_symm_apply _⟩)⟩
        obtain ⟨harc_dom_g, harc_eq_g⟩ :=
          wordMap_congr_extendM M A B hAB (S := Uk.1ᶜ) (fun a ha => hg'_out a ha) arc harc_dom_g' harc_agree
        have harc_n1 : arc ≠ [(none, false)] := fun h => by
          have hd' : y0.1 ∈ (wordMap (extendM M A B hAB g'.toHomeo) [(none, false)]).dom.1 := h ▸ harc_dom_g'
          have h1' := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g'.toHomeo) (none, false))
            (ClopenPartialMap.refl X) y0.1).mp hd'
          exact Set.disjoint_left.mp hAB h1'.1 y0.2
        have harc_n2 : arc ≠ [(none, true)] := fun h => by
          have h0 := harc_avoid 0 (by rw [h]; simp)
          have hget : arc[0]'(by rw [h]; simp) = (none, true) := by simp [h]
          exact h0.2 y0.2 hget hy0V
        have hy0_K : y0.1 ∈ Subtype.val '' Uk.1 ∪ Subtype.val '' Vk.1 := Or.inr ⟨y0, hy0V, rfl⟩
        have hend_K : ((wordMap (extendM M A B hAB g.toHomeo) arc).equiv ⟨y0.1, harc_dom_g⟩).1 ∈
            Subtype.val '' Uk.1 ∪ Subtype.val '' Vk.1 := by
          rw [harc_eq_g]
          rcases htmin_uses with ⟨ha', _, haU⟩ | ⟨hb', _, hbV⟩
          · exact Or.inl ⟨⟨_, ha'⟩, haU, rfl⟩
          · exact Or.inr ⟨⟨_, hb'⟩, hbV, rfl⟩
        exact hg_sep arc harc_ne (by omega) harc_red harc_n1 harc_n2 y0.1 hy0_K harc_dom_g hend_K
      · have htail_avoid : ∀ (j : ℕ) (hj : j < tail.length),
            let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take j)).equiv
              ⟨y0.1, ((wordMap_append_dom _ (tail.take j) (tail.drop j) y0.1).mp
                (by rwa [List.take_append_drop])).1⟩).1
            (∀ (ha' : pos ∈ A.1), tail[j] = (none, false) → ⟨pos, ha'⟩ ∉ Uk.1) ∧
            (∀ (hb' : pos ∈ B.1), tail[j] = (none, true) → ⟨pos, hb'⟩ ∉ Vk.1) := fun j hj =>
          ⟨fun ha' hEq hmem => hhit ⟨⟨j, hj⟩, Or.inl ⟨ha', hEq, hmem⟩⟩,
           fun hb' hEq hmem => hhit ⟨⟨j, hj⟩, Or.inr ⟨hb', hEq, hmem⟩⟩⟩
        have htail_agree : ∀ (j : ℕ) (hj : j < tail.length),
            let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take j)).equiv
              ⟨y0.1, ((wordMap_append_dom _ (tail.take j) (tail.drop j) y0.1).mp
                (by rwa [List.take_append_drop])).1⟩).1
            (∀ (ha' : pos ∈ A.1), tail[j] = (none, false) → ⟨pos, ha'⟩ ∈ Uk.1ᶜ) ∧
            (∀ (hb' : pos ∈ B.1), tail[j] = (none, true) → g'.toHomeo.symm ⟨pos, hb'⟩ ∈ Uk.1ᶜ) := fun j hj => by
          have h := htail_avoid j hj
          refine ⟨h.1, fun hb' hEq hmem => h.2 hb' hEq (hg'_Uk ▸ ⟨_, hmem, g'.toHomeo.apply_symm_apply _⟩)⟩
        obtain ⟨htail_dom_g, htail_eq_g⟩ :=
          wordMap_congr_extendM M A B hAB (S := Uk.1ᶜ) (fun a ha => hg'_out a ha) tail hy0_dom htail_agree
        have htail_avoid_g : ∀ (j : ℕ) (hj : j < tail.length),
            let pos := ((wordMap (extendM M A B hAB g.toHomeo) (tail.take j)).equiv
              ⟨y0.1, ((wordMap_append_dom _ (tail.take j) (tail.drop j) y0.1).mp
                (by rw [List.take_append_drop]; exact htail_dom_g)).1⟩).1
            (∀ (ha' : pos ∈ A.1), tail[j] = (none, false) → ⟨pos, ha'⟩ ∉ Uk.1) ∧
            (∀ (hb' : pos ∈ B.1), tail[j] = (none, true) → ⟨pos, hb'⟩ ∉ g.toHomeo '' Uk.1) := fun j hj => by
          have hy0_j : y0.1 ∈ (wordMap (extendM M A B hAB g'.toHomeo) (tail.take j)).dom.1 :=
            ((wordMap_append_dom _ (tail.take j) (tail.drop j) y0.1).mp (by rwa [List.take_append_drop])).1
          have hsub_agree : ∀ (j' : ℕ) (hj' : j' < (tail.take j).length),
              let pos := ((wordMap (extendM M A B hAB g'.toHomeo) ((tail.take j).take j')).equiv
                ⟨y0.1, ((wordMap_append_dom _ ((tail.take j).take j') ((tail.take j).drop j') y0.1).mp
                  (by rw [List.take_append_drop]; exact hy0_j)).1⟩).1
              (∀ (ha' : pos ∈ A.1), (tail.take j)[j'] = (none, false) → ⟨pos, ha'⟩ ∈ Uk.1ᶜ) ∧
              (∀ (hb' : pos ∈ B.1), (tail.take j)[j'] = (none, true) → g'.toHomeo.symm ⟨pos, hb'⟩ ∈ Uk.1ᶜ) := by
            intro j' hj'
            have hj'lt : j' < j := by rw [List.length_take_of_le hj.le] at hj'; exact hj'
            have h := htail_agree j' (hj'lt.trans hj)
            have ht1 : (tail.take j).take j' = tail.take j' := by rw [List.take_take, Nat.min_eq_left hj'lt.le]
            have hg1 : (tail.take j)[j'] = tail[j']'(hj'lt.trans hj) := List.getElem_take
            have hpos_eq :
                ((wordMap (extendM M A B hAB g'.toHomeo) ((tail.take j).take j')).equiv
                  ⟨y0.1, ((wordMap_append_dom _ ((tail.take j).take j') ((tail.take j).drop j') y0.1).mp
                    (by rw [List.take_append_drop]; exact hy0_j)).1⟩).1 =
                ((wordMap (extendM M A B hAB g'.toHomeo) (tail.take j')).equiv
                  ⟨y0.1, ((wordMap_append_dom _ (tail.take j') (tail.drop j') y0.1).mp
                    (by rwa [List.take_append_drop])).1⟩).1 := wordMap_cast _ ht1 _ _
            refine ⟨fun ha' hEq => ?_, fun hb' hEq => ?_⟩
            · have ha'' : _ ∈ A.1 := Eq.mp (congrArg (· ∈ A.1) hpos_eq) ha'
              have h1 := h.1 ha'' (hg1.symm.trans hEq)
              rwa [show (⟨_, ha''⟩ : A.1) = ⟨_, ha'⟩ from Subtype.ext hpos_eq.symm] at h1
            · have hb'' : _ ∈ B.1 := Eq.mp (congrArg (· ∈ B.1) hpos_eq) hb'
              have h2 := h.2 hb'' (hg1.symm.trans hEq)
              rwa [show (⟨_, hb''⟩ : B.1) = ⟨_, hb'⟩ from Subtype.ext hpos_eq.symm] at h2
          obtain ⟨hdom_j, heq_j⟩ := wordMap_congr_extendM M A B hAB (S := Uk.1ᶜ)
            (fun a ha => hg'_out a ha) (tail.take j) hy0_j hsub_agree
          have h := htail_avoid j hj
          rw [hgUk]
          refine ⟨fun ha' hEq => ?_, fun hb' hEq => ?_⟩
          · have ha'' : _ ∈ A.1 := Eq.mp (congrArg (· ∈ A.1) heq_j) ha'
            have h1 := h.1 ha'' hEq
            rwa [show (⟨_, ha''⟩ : A.1) = ⟨_, ha'⟩ from Subtype.ext heq_j.symm] at h1
          · have hb'' : _ ∈ B.1 := Eq.mp (congrArg (· ∈ B.1) heq_j) hb'
            have h2 := h.2 hb'' hEq
            rwa [show (⟨_, hb''⟩ : B.1) = ⟨_, hb'⟩ from Subtype.ext heq_j.symm] at h2
        obtain ⟨htail_del, htail_del_eq⟩ :=
          wordMap_extendM_to_deleteCellM M A B hAB g.toHomeo Uk tail htail_dom_g htail_avoid_g
        have htail_del_end : ((wordMap Mdel tail).equiv ⟨y0.1, htail_del⟩).1 = xc :=
          htail_del_eq.trans (htail_eq_g.trans hy0_end)
        obtain ⟨hinv_dom, hinv_eq⟩ := wordMap_invWord Mdel tail htail_del
        have hxc_inv_dom : xc ∈ (wordMap Mdel (invWord tail)).dom.1 := htail_del_end ▸ hinv_dom
        have hxc_inv_val : ((wordMap Mdel (invWord tail)).equiv ⟨xc, hxc_inv_dom⟩).1 = y0.1 := by
          have harg : (⟨xc, hxc_inv_dom⟩ : (wordMap Mdel (invWord tail)).dom.1) =
              ⟨((wordMap Mdel tail).equiv ⟨y0.1, htail_del⟩).1, hinv_dom⟩ := Subtype.ext htail_del_end.symm
          rw [harg, hinv_eq]
        exact hg'_av (invWord tail)
          (by intro h; simp [invWord] at h; exact htail_ne h)
          (by simp [invWord]; exact htail_len)
          (isReduced_invWord htail_red)
          ⟨xc, ha⟩ hmemUk hxc_inv_dom hxc_inv_val
  -- General cyclically reduced case (any step `t`, forward or backward):
  have helim_cyc_any : ∀ (wc : List (Option ι × Bool)), wc ≠ [] → wc.length ≤ m + 2 → IsReduced wc →
      (∀ a b, wc.head? = some a → wc.getLast? = some b → a ≠ invLetter b) →
      ∀ (xc : X) (hxc : xc ∈ (wordMap (extendM M A B hAB g'.toHomeo) wc).dom.1),
        ((wordMap (extendM M A B hAB g'.toHomeo) wc).equiv ⟨xc, hxc⟩).1 = xc →
        ∀ (t : ℕ) (ht : t < wc.length),
          let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (wc.take t)).equiv
            ⟨xc, ((wordMap_append_dom _ (wc.take t) (wc.drop t) xc).mp
              (by rwa [List.take_append_drop])).1⟩).1
          (∀ (ha : pos ∈ A.1), wc[t] = (none, false) → ⟨pos, ha⟩ ∉ Uk.1) ∧
          (∀ (hb : pos ∈ B.1), wc[t] = (none, true) → ⟨pos, hb⟩ ∉ Vk.1) := by
    intro wc hwcne hwclen hwcred hwccyc xc hxc hxcfix t ht
    obtain ⟨hx', hlen', hred', hfix', hcyc', h0'⟩ :=
      rotate_cyclically_reduced_fix (extendM M A B hAB g'.toHomeo) hwcne hwcred hwccyc hxc hxcfix ht
    let wrot := wc.drop t ++ wc.take t
    let xrot := ((wordMap (extendM M A B hAB g'.toHomeo) (wc.take t)).equiv
      ⟨xc, ((wordMap_append_dom _ (wc.take t) (wc.drop t) xc).mp
        (by rwa [List.take_append_drop])).1⟩).1
    have hlen_rot : wrot.length = wc.length := hlen'
    have hx_rot : xrot ∈ (wordMap (extendM M A B hAB g'.toHomeo) wrot).dom.1 := hx'
    have hfix_rot : ((wordMap (extendM M A B hAB g'.toHomeo) wrot).equiv ⟨xrot, hx_rot⟩).1 = xrot := hfix'
    have hwrot_ne : wrot ≠ [] := fun h => by
      rw [h] at hlen_rot; simp at hlen_rot; exact hwcne (List.eq_nil_of_length_eq_zero hlen_rot.symm)
    constructor
    · intro ha hEq
      exact helim_cyc_fwd wrot hwrot_ne (hlen_rot.le.trans hwclen) hred' hcyc' xrot hx_rot hfix_rot ha (h0'.trans hEq)
    · intro hb hEq hmemVk
      obtain ⟨hinv_dom, hinv_eq⟩ := wordMap_invWord (extendM M A B hAB g'.toHomeo) wrot hx_rot
      have hinv_dom' : xrot ∈ (wordMap (extendM M A B hAB g'.toHomeo) (invWord wrot)).dom.1 := hfix_rot ▸ hinv_dom
      have hinv_fix : ((wordMap (extendM M A B hAB g'.toHomeo) (invWord wrot)).equiv ⟨xrot, hinv_dom'⟩).1 = xrot := by
        have harg : (⟨xrot, hinv_dom'⟩ : (wordMap _ (invWord wrot)).dom.1) =
            ⟨((wordMap _ wrot).equiv ⟨xrot, hx_rot⟩).1, hinv_dom⟩ := Subtype.ext hfix_rot.symm
        rw [harg, hinv_eq]
      have hinv_ne : invWord wrot ≠ [] := by intro h; simp [invWord] at h; exact hwrot_ne h
      have hinv_len : (invWord wrot).length = wrot.length := by simp [invWord]
      have hinv_red : IsReduced (invWord wrot) := isReduced_invWord hred'
      have hinv_cyc : ∀ a b, (invWord wrot).head? = some a → (invWord wrot).getLast? = some b → a ≠ invLetter b := by
        intro a b ha' hb'
        have h1 : (invWord wrot).head? = wrot.getLast?.map invLetter := by simp [invWord, List.head?_reverse]
        have h2 : (invWord wrot).getLast? = wrot.head?.map invLetter := by simp [invWord, List.getLast?_reverse]
        rw [h1] at ha'; rw [h2] at hb'
        obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp ha'
        obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.mp hb'
        intro heq
        apply hcyc' a0 b0 ha0 hb0
        rcases a0 with ⟨ia, ba⟩; rcases b0 with ⟨ib, bb⟩
        simp only [invLetter, Prod.mk.injEq] at heq ⊢
        exact ⟨heq.1.symm, by cases ba <;> cases bb <;> simp at heq ⊢⟩
      have hpos_last : wrot.length - 1 < (invWord wrot).length := by
        have : 0 < wrot.length := List.length_pos_of_ne_nil hwrot_ne; omega
      obtain ⟨hx'', hlen'', hred'', hfix'', hcyc'', h0''⟩ :=
        rotate_cyclically_reduced_fix (extendM M A B hAB g'.toHomeo) hinv_ne hinv_red hinv_cyc hinv_dom' hinv_fix hpos_last
      have hlast_inv : (invWord wrot)[wrot.length - 1]'hpos_last = (none, false) := by
        have hlast_eq : (invWord wrot).getLast hinv_ne = (invWord wrot)[wrot.length - 1]'hpos_last := by
          rw [List.getLast_eq_getElem]; congr 1; exact congrArg (· - 1) hinv_len
        rw [← hlast_eq]
        have hget : (invWord wrot).getLast? = some (none, false) := by
          rw [show (invWord wrot).getLast? = wrot.head?.map invLetter by simp [invWord, List.getLast?_reverse]]
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hwrot_ne), h0', hEq]
          rfl
        rw [List.getLast?_eq_some_getLast hinv_ne] at hget
        exact Option.some.inj hget
      let xrot2 := ((wordMap (extendM M A B hAB g'.toHomeo) ((invWord wrot).take (wrot.length - 1))).equiv
        ⟨xrot, ((wordMap_append_dom _ _ _ xrot).mp (by rwa [List.take_append_drop])).1⟩).1
      have hxrot2_eq : xrot2 = (g'.toHomeo.symm ⟨xrot, hb⟩).1 := by
        have hsplit : invWord wrot = (invWord wrot).take (wrot.length - 1) ++ [(none, false)] := by
          have h1 := (List.dropLast_append_getLast hinv_ne).symm
          rw [List.dropLast_eq_take, hinv_len, List.getLast_eq_getElem] at h1
          have h2 : (invWord wrot)[(invWord wrot).length - 1]'(by omega) = (none, false) := by
            simpa [hinv_len] using hlast_inv
          rw [h2] at h1; exact h1
        have hy_split_dom : xrot ∈ (wordMap (extendM M A B hAB g'.toHomeo)
            ((invWord wrot).take (wrot.length - 1) ++ [(none, false)])).dom.1 := hsplit ▸ hinv_dom'
        have hy_split := (wordMap_append_dom (extendM M A B hAB g'.toHomeo)
          ((invWord wrot).take (wrot.length - 1)) [(none, false)] xrot).mp hy_split_dom
        have hstep_end : ((wordMap (extendM M A B hAB g'.toHomeo) [(none, false)]).equiv ⟨xrot2, hy_split.2⟩).1 = xrot := by
          rw [← wordMap_append_apply _ _ _ hy_split_dom]
          exact (wordMap_cast _ hsplit.symm hy_split_dom hinv_dom').trans hinv_fix
        have h1' := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g'.toHomeo) (none, false))
          (ClopenPartialMap.refl X) xrot2).mp hy_split.2
        have hg_eq : g'.toHomeo ⟨xrot2, h1'.1⟩ = ⟨xrot, hb⟩ := Subtype.ext hstep_end
        exact congrArg Subtype.val ((g'.toHomeo.symm_apply_eq).mpr hg_eq.symm).symm
      have hxrot2_A : xrot2 ∈ A.1 := hxrot2_eq ▸ (g'.toHomeo.symm ⟨xrot, hb⟩).2
      have hxrot2_Uk : (⟨xrot2, hxrot2_A⟩ : A.1) ∈ Uk.1 := by
        have h1' : (⟨xrot2, hxrot2_A⟩ : A.1) = g'.toHomeo.symm ⟨xrot, hb⟩ := Subtype.ext hxrot2_eq
        rw [h1']
        have hmem' : (⟨xrot, hb⟩ : B.1) ∈ g'.toHomeo '' Uk.1 := hg'_Uk.symm ▸ hmemVk
        rcases hmem' with ⟨a, haU, haEq⟩
        rwa [← haEq, g'.toHomeo.symm_apply_apply]
      have hrot2_ne : (invWord wrot).drop (wrot.length - 1) ++ (invWord wrot).take (wrot.length - 1) ≠ [] := by
        intro h; rw [h] at hlen''; simp at hlen''; exact hinv_ne (List.eq_nil_of_length_eq_zero hlen''.symm)
      exact helim_cyc_fwd _ hrot2_ne (by rw [hlen'', hinv_len, hlen_rot]; exact hwclen)
        hred'' hcyc'' xrot2 hx'' hfix'' hxrot2_A (h0''.trans hlast_inv) hxrot2_Uk
  -- Finally deduce for arbitrary (possibly non-cyclically-reduced) `w`!
  intro w hwne hwlen hwred x hx hfix s_idx hs
  obtain ⟨wc, xc, hxc, hwcne, hwclen, hwcred, hwcfix, hwccyc, hwc_eq_cyc, _⟩ :=
    exists_cyclically_reduced_fix (extendM M A B hAB g'.toHomeo) hwne hwred hx hfix
  by_cases hlt : wc.length < w.length
  · have hwc_agree : ∀ (t : ℕ) (ht : t < wc.length),
        let pos := ((wordMap (extendM M A B hAB g'.toHomeo) (wc.take t)).equiv
          ⟨xc, ((wordMap_append_dom _ (wc.take t) (wc.drop t) xc).mp
            (by rwa [List.take_append_drop])).1⟩).1
        (∀ (ha' : pos ∈ A.1), wc[t] = (none, false) → ⟨pos, ha'⟩ ∈ Uk.1ᶜ) ∧
        (∀ (hb' : pos ∈ B.1), wc[t] = (none, true) → g'.toHomeo.symm ⟨pos, hb'⟩ ∈ Uk.1ᶜ) := fun t ht => by
      have h := helim_cyc_any wc hwcne (hwclen.trans hwlen) hwcred hwccyc xc hxc hwcfix t ht
      refine ⟨h.1, fun hb' hEq hmem => h.2 hb' hEq (hg'_Uk ▸ ⟨_, hmem, g'.toHomeo.apply_symm_apply _⟩)⟩
    obtain ⟨hxc_g, hxc_eq⟩ := wordMap_congr_extendM M A B hAB (S := Uk.1ᶜ)
      (fun a ha => hg'_out a ha) wc hxc hwc_agree
    exact (hg_nc wc hwcne (by omega) hwcred xc hxc_g (hxc_eq.trans hwcfix)).elim
  · exact helim_cyc_any w hwne hwlen hwred (hwc_eq_cyc (le_antisymm hwclen (not_lt.mp hlt))) x hx hfix s_idx hs


end BaireCompletion
end Paper3
