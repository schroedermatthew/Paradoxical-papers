import Paper3.BareTreeWalks

/-!
# Paper 3, Appendix A.1: Simple cycles in the rerooting multigraph and cyclic orientations

Defines `IsSimpleCycle`, proves every nonrigid component contains a simple cycle
(`exists_simpleCycle_of_not_isRigid`), and establishes rotation, reversal, and orientation-set
invariance (`rotCycle`, `isSimpleCycle_reverse`, `orientations_eq_of_mem`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

/-! ### Lemma A.1: Simple cycles, canonical orientations, and Borel nonrigid choice (Appendix A.1) -/

/-- A simple cycle `(t, cy)` in the rerooting multigraph `Q` of `BareTree spec`. -/
def IsSimpleCycle (t : BareTree spec) (cy : List spec.Col) : Prop :=
  2 ≤ cy.length ∧
  cy.IsChain (· ≠ ·) ∧
  cy.head? ≠ cy.getLast? ∧
  (∀ (k : ℕ) (hk : k < cy.length),
    ((bareWalkEnd spec (cy.take k) t).1 (RWord.single cy[k])).1 = true) ∧
  bareWalkEnd spec cy t = t ∧
  ∀ (i j : ℕ), i < j → j < cy.length →
    bareWalkEnd spec (cy.take i) t ≠ bareWalkEnd spec (cy.take j) t

theorem isSimpleCycle_adj_ne {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) (i : ℕ) (hi : i < cy.length) :
    cy[i] ≠ cy[(i + 1) % cy.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases hlt : i + 1 < cy.length
  · have hmod : (i + 1) % cy.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact List.isChain_iff_getElem.mp hcy.2.1 i hlt
  · have heq : i + 1 = cy.length := by omega
    have hmod : (i + 1) % cy.length = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod]
    have h0pos : 0 < cy.length := by omega
    have h0 : cy.head? = some (cy[0]'h0pos) := List.head?_eq_getElem? ▸ List.getElem?_eq_getElem h0pos
    have hl : cy.getLast? = some (cy[i]'hi) := by
      rw [List.getLast?_eq_getElem?]; simp [show cy.length - 1 = i by omega]
    intro h
    apply hcy.2.2.1
    rw [h0, hl, h]

/-- Every nonrigid tree has a simple cycle in its rerooting component. -/
theorem exists_simpleCycle_of_not_isRigid {t : BareTree spec} (hnr : ¬ spec.IsRigid t) :
    ∃ (x : BareTree spec) (cy : List spec.Col), spec.Reachable t x ∧ spec.IsSimpleCycle x cy := by
  let P (n : ℕ) : Prop :=
    ∃ (x : BareTree spec) (l : List spec.Col),
      spec.Reachable t x ∧ l.length = n ∧ 1 ≤ l.length ∧ l.IsChain (· ≠ ·) ∧
      (∀ (k : ℕ) (hk : k < l.length),
        ((bareWalkEnd spec (l.take k) x).1 (RWord.single l[k])).1 = true) ∧
      bareWalkEnd spec l x = x
  have hex : ∃ n, P n := by
    simp only [IsRigid] at hnr
    push Not at hnr
    obtain ⟨u, v, hu, hv, heq, hne⟩ := hnr
    let x := bareWalkEnd spec u.1 t
    let w := wordBetween u v
    have hwx : (x.1 w).1 = true := by
      have hc := (spec.bareWalkEnd_present_coords t u hu).2 w
      rw [hc.1]; dsimp only [w, wordBetween]; rw [foldr_step_reverse_cancel]; exact hv
    have hwne : w ≠ RWord.nil := fun h => hne (by
      have h1 : u.1.foldr RWord.step w = v := foldr_step_reverse_cancel u.1 v
      rw [h, spec.foldr_step_nil u.1 u.2] at h1
      exact h1)
    have hpos : 1 ≤ w.1.length := List.length_pos_of_ne_nil (fun h => hwne (Subtype.ext h))
    refine ⟨w.1.length, x, w.1, ⟨u, hu, rfl⟩, rfl, hpos, w.2,
      (spec.bareWalkEnd_present_coords x w hwx).1, ?_⟩
    dsimp only [x, w]
    rw [spec.bareWalkEnd_wordBetween u v t, heq]
  let n₀ := Nat.find hex
  obtain ⟨x, cy, hreach, hlen, hpos, hchain, hact, hclosed⟩ := Nat.find_spec hex
  have hmin : ∀ m < n₀, ¬ P m := fun m hm => Nat.find_min hex hm
  have hlen2 : 2 ≤ cy.length := by
    by_contra hlt
    have h1 : cy.length = 1 := by omega
    cases cy with
    | nil => simp at h1
    | cons c rest =>
      cases rest with
      | nil =>
        have hc_act : (x.1 (RWord.single c)).1 = true := by
          have := hact 0 (by simp)
          simpa [bareWalkEnd] using this
        rw [bareWalkEnd, bareWalkEnd] at hclosed
        exact spec.bareTurn_ne_self c hc_act hclosed
      | cons _ _ => simp at h1
  have hhl : cy.head? ≠ cy.getLast? := by
    intro heq
    cases cy with
    | nil => simp at hpos
    | cons c rest =>
      have hrest_ne : rest ≠ [] := fun h => by rw [h] at hlen2; simp at hlen2
      have hlast_eq : rest.getLast hrest_ne = c := by
        have h1 : (c :: rest).getLast? = some (rest.getLast hrest_ne) := by
          cases rest with
          | nil => exact (hrest_ne rfl).elim
          | cons b bs => simp [List.getLast?_eq_some_getLast]
        simp [h1] at heq
        exact heq.symm
      let mid := rest.dropLast
      have hrest_split : rest = mid ++ [c] := by
        have := List.dropLast_append_getLast hrest_ne
        rw [hlast_eq] at this; exact this.symm
      have hmid_pos : 1 ≤ mid.length := by
        by_contra h0
        have hm0 : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hm0] at hrest_split
        rw [hrest_split] at hchain
        simp at hchain
      have hmid_lt : mid.length < n₀ := by
        have hlen_split := congrArg List.length hrest_split
        have hlen' : (c :: rest).length = n₀ := hlen
        simp at hlen_split hlen'; omega
      have hc_act : (x.1 (RWord.single c)).1 = true := by
        have := hact 0 (by simp)
        simpa [bareWalkEnd] using this
      let x' := spec.bareTurn c x
      have hx'_reach : spec.Reachable t x' :=
        spec.reachable_trans hreach ⟨RWord.single c, hc_act, rfl⟩
      have hmid_chain : mid.IsChain (· ≠ ·) := by
        have h1 : rest.IsChain (· ≠ ·) := hchain.tail
        rw [hrest_split] at h1
        exact h1.left_of_append
      have hmid_act : ∀ (k : ℕ) (hk : k < mid.length),
          ((bareWalkEnd spec (mid.take k) x').1 (RWord.single mid[k])).1 = true := by
        intro k hk
        have hk' : k + 1 < (c :: rest).length := by
          have := congrArg List.length hrest_split; simp at this ⊢; omega
        have htake : (c :: rest).take (k + 1) = c :: mid.take k := by
          rw [hrest_split]; simp [List.take_append_of_le_length (Nat.le_of_lt hk)]
        have hget : (c :: rest)[k + 1]'hk' = mid[k]'hk := by
          simp [hrest_split, List.getElem_append_left hk]
        have hstep := hact (k + 1) hk'
        rw [htake, hget] at hstep
        exact hstep
      have hmid_closed : bareWalkEnd spec mid x' = x' := by
        have h1 : bareWalkEnd spec (c :: rest) x = spec.bareTurn c (bareWalkEnd spec mid x') := by
          rw [hrest_split]
          simp only [bareWalkEnd, spec.bareWalkEnd_append]
          rfl
        rw [hclosed] at h1
        have h2 := congrArg (spec.bareTurn c) h1
        rw [spec.bareTurn_invol] at h2
        exact h2.symm
      exact hmin mid.length hmid_lt ⟨x', mid, hx'_reach, rfl, hmid_pos, hmid_chain, hmid_act, hmid_closed⟩
  have hdist : ∀ i j, i < j → j < cy.length →
      bareWalkEnd spec (cy.take i) x ≠ bareWalkEnd spec (cy.take j) x := by
    intro i j hij hj heq
    let sub := (cy.drop i).take (j - i)
    have hsub_len : sub.length = j - i := by simp [sub]; omega
    have hsub_pos : 1 ≤ sub.length := by omega
    have hsub_lt : sub.length < n₀ := by omega
    let xi := bareWalkEnd spec (cy.take i) x
    have htake_chain : (cy.take i).IsChain (· ≠ ·) := hchain.take i
    have htake_act : ∀ (k : ℕ) (hk : k < (cy.take i).length),
        ((bareWalkEnd spec ((cy.take i).take k) x).1 (RWord.single (cy.take i)[k])).1 = true := by
      intro k hk
      have hk' : k < cy.length := by simp at hk; omega
      have hki : k < i := by simp at hk; omega
      have ht : (cy.take i).take k = cy.take k := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hki)]
      simpa [ht, List.getElem_take] using hact k hk'
    have hxi_reach : spec.Reachable t xi :=
      spec.reachable_trans hreach ⟨⟨cy.take i, htake_chain⟩,
        spec.present_of_active_chain x (cy.take i) htake_chain htake_act, rfl⟩
    have hsub_chain : sub.IsChain (· ≠ ·) := (hchain.drop i).take (j - i)
    have hsub_act : ∀ (k : ℕ) (hk : k < sub.length),
        ((bareWalkEnd spec (sub.take k) xi).1 (RWord.single sub[k])).1 = true := by
      intro k hk
      have hk' : i + k < cy.length := by omega
      have hcat : cy.take i ++ sub.take k = cy.take (i + k) := by
        simp only [sub, List.take_take, Nat.min_eq_left (show k ≤ j - i by omega)]
        rw [← List.take_add]
      have hget : sub[k] = cy[i + k] := by simp [sub]
      dsimp only [xi]
      rw [← spec.bareWalkEnd_append, hcat, hget]
      exact hact (i + k) hk'
    have hsub_closed : bareWalkEnd spec sub xi = xi := by
      have hcat : cy.take i ++ sub = cy.take j := by
        simp only [sub]; rw [← List.take_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
      dsimp only [xi]
      rw [← spec.bareWalkEnd_append, hcat, ← heq]
    exact hmin sub.length hsub_lt ⟨xi, sub, hxi_reach, rfl, hsub_pos, hsub_chain, hsub_act, hsub_closed⟩
  exact ⟨x, cy, hreach, hlen2, hchain, hhl, hact, hclosed, hdist⟩

/-- Rotate a cycle `(t, cy)` forward by `k` steps. -/
def rotCycle (t : BareTree spec) (cy : List spec.Col) (k : ℕ) : BareTree spec × List spec.Col :=
  (bareWalkEnd spec (cy.take k) t, cy.drop k ++ cy.take k)

theorem rotCycle_take_eq {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) {k i : ℕ} (hk : k < cy.length) (hi : i ≤ cy.length) :
    bareWalkEnd spec ((cy.drop k ++ cy.take k).take i) (bareWalkEnd spec (cy.take k) t) =
      bareWalkEnd spec (cy.take ((k + i) % cy.length)) t := by
  by_cases hle : k + i ≤ cy.length
  · have htake : (cy.drop k ++ cy.take k).take i = (cy.drop k).take i :=
      List.take_append_of_le_length (by simp; omega)
    rw [htake, ← spec.bareWalkEnd_append, ← List.take_add]
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [heq, Nat.mod_self, List.take_length, List.take_zero, hcy.2.2.2.2.1]; rfl
  · have htake : (cy.drop k ++ cy.take k).take i = cy.drop k ++ cy.take (k + i - cy.length) := by
      have hdrop_le : (cy.drop k).length ≤ i := by simp only [List.length_drop]; omega
      rw [List.take_append, List.take_of_length_le hdrop_le, List.take_take]
      congr 2
      rw [Nat.min_eq_left (by simp only [List.length_drop]; omega)]
      simp only [List.length_drop]; omega
    rw [htake, ← spec.bareWalkEnd_append, ← List.append_assoc, List.take_append_drop,
      spec.bareWalkEnd_append, hcy.2.2.2.2.1]
    have hmod : (k + i) % cy.length = k + i - cy.length := by
      have h1 : k + i = cy.length + (k + i - cy.length) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

theorem rotCycle_getElem {cy : List spec.Col} {k i : ℕ} (hk : k < cy.length) (hi : i < cy.length) :
    (cy.drop k ++ cy.take k)[i]'(by simp; omega) = cy[(k + i) % cy.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h : i < cy.length - k
  · have h1 : i < (cy.drop k).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_drop]
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]
  · have h1 : (cy.drop k).length ≤ i := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_take]
    congr 1
    have h2 : k + i = cy.length + (i - (cy.length - k)) := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp

theorem isSimpleCycle_rotCycle {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) {k : ℕ} (hk : k < cy.length) :
    spec.IsSimpleCycle (spec.rotCycle t cy k).1 (spec.rotCycle t cy k).2 := by
  let cy' := cy.drop k ++ cy.take k
  have hlen' : cy'.length = cy.length := by simp [cy']; omega
  change spec.IsSimpleCycle (bareWalkEnd spec (cy.take k) t) cy'
  refine ⟨by rw [hlen']; exact hcy.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i < cy.length := by omega
    have hi1' : i + 1 < cy.length := by omega
    have h1 := spec.rotCycle_getElem hk hi'
    have h2 := spec.rotCycle_getElem hk hi1'
    have hmod : ((k + i) % cy.length + 1) % cy.length = (k + (i + 1)) % cy.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hne := spec.isSimpleCycle_adj_ne hcy ((k + i) % cy.length) (Nat.mod_lt _ (by omega))
    simp only [hmod] at hne
    simpa only [cy', h1, h2] using hne
  · have hpos : 0 < cy'.length := by omega
    have h0 : cy'.head? = some (cy'[0]'hpos) := List.head?_eq_getElem? ▸ List.getElem?_eq_getElem hpos
    have hlast_lt : cy.length - 1 < cy'.length := by omega
    have hl : cy'.getLast? = some (cy'[cy.length - 1]'hlast_lt) := by
      rw [List.getLast?_eq_getElem?]; simp [hlen', show cy.length - 1 < cy.length by omega]
    intro heq
    rw [h0, hl] at heq
    have h1 := spec.rotCycle_getElem hk (show 0 < cy.length by omega)
    have h2 := spec.rotCycle_getElem hk (show cy.length - 1 < cy.length by omega)
    have hmod1 : (k + 0) % cy.length = k := Nat.mod_eq_of_lt hk
    have hmod2 : ((k + (cy.length - 1)) % cy.length + 1) % cy.length = k := by
      rw [Nat.mod_add_mod, show k + (cy.length - 1) + 1 = k + cy.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hne := spec.isSimpleCycle_adj_ne hcy ((k + (cy.length - 1)) % cy.length) (Nat.mod_lt _ (by omega))
    simp only [hmod2] at hne
    have hval := Option.some.inj heq
    simp only [cy'] at hval
    rw [h1, h2] at hval
    simp only [hmod1] at hval
    exact hne hval.symm
  · intro i hi
    have hi' : i < cy.length := by omega
    simp only [cy']
    rw [spec.rotCycle_take_eq hcy hk (Nat.le_of_lt hi'), spec.rotCycle_getElem hk hi']
    exact hcy.2.2.2.1 ((k + i) % cy.length) (Nat.mod_lt _ (by omega))
  · have h := spec.rotCycle_take_eq hcy hk le_rfl
    rw [List.take_of_length_le (by simp; omega), Nat.add_mod_right, Nat.mod_eq_of_lt hk] at h
    exact h
  · intro i j hij hj
    have hi' : i < cy.length := by omega
    have hj' : j < cy.length := by omega
    simp only [cy']
    rw [spec.rotCycle_take_eq hcy hk (Nat.le_of_lt hi'), spec.rotCycle_take_eq hcy hk (Nat.le_of_lt hj')]
    have hne : (k + i) % cy.length ≠ (k + j) % cy.length := by
      intro heq
      have h1 : k + j = (k + i) + (j - i) := by omega
      have hmod_eq : ((k + i) % cy.length + (j - i)) % cy.length = (k + i) % cy.length := by
        rw [Nat.mod_add_mod, ← h1]; exact heq.symm
      have hlt : j - i < cy.length := by omega
      have h2 : (k + i) % cy.length < cy.length := Nat.mod_lt _ (by omega)
      by_cases hs : (k + i) % cy.length + (j - i) < cy.length
      · rw [Nat.mod_eq_of_lt hs] at hmod_eq; omega
      · have hsub : ((k + i) % cy.length + (j - i)) % cy.length =
            (k + i) % cy.length + (j - i) - cy.length := by
          have ha : (k + i) % cy.length + (j - i) =
              cy.length + ((k + i) % cy.length + (j - i) - cy.length) := by omega
          conv_lhs => rw [ha]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod_eq; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcy.2.2.2.2.2 _ _ hlt (Nat.mod_lt _ (by omega))
    · exact (hcy.2.2.2.2.2 _ _ hgt (Nat.mod_lt _ (by omega))).symm

theorem reverse_cycle_take_eq {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) {i : ℕ} (hi : i ≤ cy.length) :
    bareWalkEnd spec (cy.reverse.take i) t = bareWalkEnd spec (cy.take ((cy.length - i) % cy.length)) t := by
  by_cases hi0 : i = 0
  · subst hi0; simp [bareWalkEnd]
  · have htake : cy.reverse.take i = (cy.drop (cy.length - i)).reverse := by
      rw [List.take_reverse]
    rw [htake]
    have hsplit : t = bareWalkEnd spec (cy.drop (cy.length - i)) (bareWalkEnd spec (cy.take (cy.length - i)) t) := by
      rw [← spec.bareWalkEnd_append, List.take_append_drop, hcy.2.2.2.2.1]
    conv_lhs => rw [hsplit]
    rw [spec.bareWalkEnd_reverse_invol]
    have hmod : (cy.length - i) % cy.length = cy.length - i := Nat.mod_eq_of_lt (by omega)
    rw [hmod]

theorem isSimpleCycle_reverse {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) : spec.IsSimpleCycle t cy.reverse := by
  refine ⟨by simpa using hcy.1, RWord.reverse_isChain hcy.2.1, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_reverse, List.getLast?_reverse]; exact hcy.2.2.1.symm
  · intro k hk
    have hk' : k < cy.length := by simpa using hk
    rw [spec.reverse_cycle_take_eq hcy (Nat.le_of_lt hk'), List.getElem_reverse]
    have hprev : bareWalkEnd spec (cy.take ((cy.length - k) % cy.length)) t =
        spec.bareTurn cy[cy.length - 1 - k] (bareWalkEnd spec (cy.take (cy.length - 1 - k)) t) := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.sub_zero, Nat.mod_self, List.take_zero, bareWalkEnd]
        have hsplit : cy = cy.take (cy.length - 1) ++ [cy[cy.length - 1]'(by omega)] := by
          have hne : cy ≠ [] := fun h => by rw [h] at hk'; simp at hk'
          have h1 := List.dropLast_append_getLast hne
          rw [List.dropLast_eq_take, List.getLast_eq_getElem] at h1
          exact h1.symm
        conv_lhs => rw [← hcy.2.2.2.2.1, hsplit]
        rw [spec.bareWalkEnd_append]; rfl
      · have hmod : (cy.length - k) % cy.length = cy.length - k := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hstep : cy.take (cy.length - k) =
            cy.take (cy.length - 1 - k) ++ [cy[cy.length - 1 - k]'(by omega)] := by
          have h1 : cy.length - k = (cy.length - 1 - k) + 1 := by omega
          rw [h1, List.take_succ_eq_append_getElem (by omega)]
        rw [hstep, spec.bareWalkEnd_append]; rfl
    rw [hprev]
    exact spec.bareTurn_stays _ (hcy.2.2.2.1 (cy.length - 1 - k) (by omega))
  · have h := spec.reverse_cycle_take_eq hcy le_rfl
    have htake : cy.reverse.take cy.length = cy.reverse := by
      rw [← List.length_reverse (as := cy), List.take_length]
    rw [htake] at h
    simpa [bareWalkEnd] using h
  · intro i j hij hj
    have hj' : j < cy.length := by simpa using hj
    have hi' : i < cy.length := by omega
    rw [spec.reverse_cycle_take_eq hcy (Nat.le_of_lt hi'),
      spec.reverse_cycle_take_eq hcy (Nat.le_of_lt hj')]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.sub_zero, Nat.mod_self]
      have hmodj : (cy.length - j) % cy.length = cy.length - j := Nat.mod_eq_of_lt (by omega)
      rw [hmodj]
      exact hcy.2.2.2.2.2 0 (cy.length - j) (by omega) (by omega)
    · have hmodi : (cy.length - i) % cy.length = cy.length - i := Nat.mod_eq_of_lt (by omega)
      have hmodj : (cy.length - j) % cy.length = cy.length - j := Nat.mod_eq_of_lt (by omega)
      rw [hmodi, hmodj]
      exact (hcy.2.2.2.2.2 (cy.length - j) (cy.length - i) (by omega) (by omega)).symm

/-- All `2 * cy.length` oriented listings of a cycle `(t, cy)`. -/
def orientations (t : BareTree spec) (cy : List spec.Col) : Finset (BareTree spec × List spec.Col) :=
  (Finset.univ : Finset (Fin cy.length)).image (fun k => spec.rotCycle t cy k.1) ∪
  (Finset.univ : Finset (Fin cy.length)).image (fun k => spec.rotCycle t cy.reverse k.1)

theorem self_mem_orientations (t : BareTree spec) {cy : List spec.Col} (hpos : 0 < cy.length) :
    (t, cy) ∈ spec.orientations t cy := by
  refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, ?_⟩)
  simp [rotCycle, bareWalkEnd]

theorem rotCycle_rotCycle {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) {k₁ k₂ : ℕ} (hk₁ : k₁ < cy.length) (hk₂ : k₂ < cy.length) :
    spec.rotCycle (spec.rotCycle t cy k₁).1 (spec.rotCycle t cy k₁).2 k₂ =
      spec.rotCycle t cy ((k₁ + k₂) % cy.length) := by
  refine Prod.ext (spec.rotCycle_take_eq hcy hk₁ (Nat.le_of_lt hk₂)) ?_
  have hlen1 : (cy.drop k₁ ++ cy.take k₁).length = cy.length := by simp; omega
  apply List.ext_getElem
  · simp [rotCycle, hlen1]; omega
  · intro i h1 h2
    have hi : i < cy.length := by simp [rotCycle] at h2; omega
    have ha := spec.rotCycle_getElem (cy := cy.drop k₁ ++ cy.take k₁) (k := k₂) (i := i)
      (by omega) (by omega)
    have hb := spec.rotCycle_getElem (cy := cy) (k := k₁) (i := (k₂ + i) % cy.length)
      hk₁ (Nat.mod_lt _ (by omega))
    have hc := spec.rotCycle_getElem (cy := cy) (k := (k₁ + k₂) % cy.length) (i := i)
      (Nat.mod_lt _ (by omega)) hi
    simp only [rotCycle] at ha hb hc ⊢
    rw [ha]
    have hmod1 : (k₂ + i) % (cy.drop k₁ ++ cy.take k₁).length = (k₂ + i) % cy.length := by rw [hlen1]
    simp only [hmod1]
    rw [hb, hc]
    congr 1
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

theorem rev_rotCycle {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) {k : ℕ} (hk : k < cy.length) :
    ((spec.rotCycle t cy k).1, (spec.rotCycle t cy k).2.reverse) =
      spec.rotCycle t cy.reverse ((cy.length - k) % cy.length) := by
  refine Prod.ext ?_ ?_
  · have h := spec.reverse_cycle_take_eq hcy (i := (cy.length - k) % cy.length)
      (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
    have hsub : (cy.length - (cy.length - k) % cy.length) % cy.length = k := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hlt : cy.length - k < cy.length := by omega
        rw [Nat.mod_eq_of_lt hlt, show cy.length - (cy.length - k) = k by omega,
          Nat.mod_eq_of_lt hk]
    rw [hsub] at h; exact h.symm
  · by_cases hk0 : k = 0
    · subst hk0; simp [rotCycle]
    · have hmod : (cy.length - k) % cy.length = cy.length - k := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp only [rotCycle, List.reverse_append, List.drop_reverse, List.take_reverse,
        show cy.length - (cy.length - k) = k by omega]

theorem orientations_eq_of_mem {t : BareTree spec} {cy : List spec.Col}
    (hcy : spec.IsSimpleCycle t cy) {p : BareTree spec × List spec.Col}
    (hp : p ∈ spec.orientations t cy) :
    spec.orientations p.1 p.2 = spec.orientations t cy := by
  have hsub : ∀ {t₁ cy₁ t₂ cy₂}, spec.IsSimpleCycle t₁ cy₁ →
      (t₂, cy₂) ∈ spec.orientations t₁ cy₁ → spec.orientations t₂ cy₂ ⊆ spec.orientations t₁ cy₁ := by
    intro t₁ cy₁ t₂ cy₂ h1 hmem q hq
    have hrev1 : spec.IsSimpleCycle t₁ cy₁.reverse := spec.isSimpleCycle_reverse h1
    have hpos1 : 0 < cy₁.length := by have := h1.1; omega
    simp only [orientations, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem hq ⊢
    rcases hmem with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩
    · rcases Prod.mk.inj hk₁ with ⟨rfl, rfl⟩
      rcases hq with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
      · left
        have hk2 : k₂.1 < cy₁.length := by
          have := k₂.2; simp at this; omega
        refine ⟨⟨(k₁.1 + k₂.1) % cy₁.length, Nat.mod_lt _ hpos1⟩, ?_⟩
        exact (spec.rotCycle_rotCycle h1 k₁.2 hk2).symm
      · right
        have hk2 : k₂.1 < cy₁.length := by
          have := k₂.2; simp at this; omega
        have hrr := spec.rev_rotCycle h1 k₁.2
        have hrr1 := congrArg Prod.fst hrr
        have hrr2 := congrArg Prod.snd hrr
        have hlen_rev : cy₁.reverse.length = cy₁.length := List.length_reverse
        refine ⟨⟨((cy₁.length - k₁.1) % cy₁.length + k₂.1) % cy₁.length, Nat.mod_lt _ hpos1⟩, ?_⟩
        have hrot := spec.rotCycle_rotCycle hrev1 (k₁ := (cy₁.length - k₁.1) % cy₁.length) (k₂ := k₂.1)
          (by rw [hlen_rev]; exact Nat.mod_lt _ hpos1) (by rw [hlen_rev]; exact hk2)
        rw [hlen_rev] at hrot
        rw [← hrot]
        simp only [rotCycle] at hrr1 hrr2 ⊢
        rw [hrr1, hrr2]
    · rcases Prod.mk.inj hk₁ with ⟨rfl, rfl⟩
      have hlen_rev : cy₁.reverse.length = cy₁.length := List.length_reverse
      rcases hq with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
      · right
        have hk2 : k₂.1 < cy₁.length := by
          have := k₂.2; simp at this; omega
        refine ⟨⟨(k₁.1 + k₂.1) % cy₁.length, Nat.mod_lt _ hpos1⟩, ?_⟩
        have hrot := spec.rotCycle_rotCycle hrev1 (k₁ := k₁.1) (k₂ := k₂.1)
          (by rw [hlen_rev]; exact k₁.2) (by rw [hlen_rev]; exact hk2)
        rw [hlen_rev] at hrot
        exact hrot.symm
      · left
        have hk2 : k₂.1 < cy₁.length := by
          have := k₂.2; simp at this; omega
        have hrr := spec.rev_rotCycle hrev1 (k := k₁.1) (by rw [hlen_rev]; exact k₁.2)
        rw [List.reverse_reverse, hlen_rev] at hrr
        have hrr1 := congrArg Prod.fst hrr
        have hrr2 := congrArg Prod.snd hrr
        refine ⟨⟨((cy₁.length - k₁.1) % cy₁.length + k₂.1) % cy₁.length, Nat.mod_lt _ hpos1⟩, ?_⟩
        have hrot := spec.rotCycle_rotCycle h1 (k₁ := (cy₁.length - k₁.1) % cy₁.length) (k₂ := k₂.1)
          (Nat.mod_lt _ hpos1) hk2
        rw [← hrot]
        simp only [rotCycle] at hrr1 hrr2 ⊢
        rw [hrr1, hrr2]
  have hp_cyc : spec.IsSimpleCycle p.1 p.2 := by
    simp only [orientations, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact spec.isSimpleCycle_rotCycle hcy k.2
    · exact spec.isSimpleCycle_rotCycle (spec.isSimpleCycle_reverse hcy) (by simp)
  have hpos : 0 < cy.length := by have := hcy.1; omega
  have hself_mem : (t, cy) ∈ spec.orientations p.1 p.2 := by
    simp only [orientations, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      have hlen' : (spec.rotCycle t cy k.1).2.length = cy.length := by simp [rotCycle]
      refine ⟨⟨(cy.length - k.1) % cy.length, by rw [hlen']; exact Nat.mod_lt _ hpos⟩, ?_⟩
      have hrot := spec.rotCycle_rotCycle hcy (k₁ := k.1) (k₂ := (cy.length - k.1) % cy.length)
        k.2 (Nat.mod_lt _ hpos)
      have hmod : (k.1 + (cy.length - k.1) % cy.length) % cy.length = 0 := by
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · have hlt : cy.length - k.1 < cy.length := by omega
          rw [Nat.mod_eq_of_lt hlt, show k.1 + (cy.length - k.1) = cy.length by omega, Nat.mod_self]
      rw [hrot, hmod]; simp [rotCycle, bareWalkEnd]
    · right
      have hlen' : (spec.rotCycle t cy.reverse k.1).2.length = cy.length := by simp [rotCycle]
      have hlen_rev : cy.reverse.length = cy.length := List.length_reverse
      have hrev := spec.isSimpleCycle_reverse hcy
      have hrr := spec.rev_rotCycle hrev (k := k.1) (by rw [hlen_rev]; exact k.2)
      rw [List.reverse_reverse, hlen_rev] at hrr
      have hrr1 := congrArg Prod.fst hrr
      have hrr2 := congrArg Prod.snd hrr
      refine ⟨⟨k.1, by rw [hlen']; exact k.2⟩, ?_⟩
      have hrot := spec.rotCycle_rotCycle hcy (k₁ := (cy.length - k.1) % cy.length) (k₂ := k.1)
        (Nat.mod_lt _ hpos) k.2
      have hmod : ((cy.length - k.1) % cy.length + k.1) % cy.length = 0 := by
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · have hlt : cy.length - k.1 < cy.length := by omega
          rw [Nat.mod_eq_of_lt hlt, show cy.length - k.1 + k.1 = cy.length by omega, Nat.mod_self]
      have hstep : spec.rotCycle (spec.rotCycle t cy.reverse k.1).1 (spec.rotCycle t cy.reverse k.1).2.reverse k.1 =
          spec.rotCycle (spec.rotCycle t cy ((cy.length - k.1) % cy.length)).1
            (spec.rotCycle t cy ((cy.length - k.1) % cy.length)).2 k.1 := by
        simp only [rotCycle] at hrr1 hrr2 ⊢
        rw [hrr1, hrr2]
      rw [hstep, hrot, hmod]
      simp [rotCycle, bareWalkEnd]
  exact Finset.Subset.antisymm (hsub hcy hp) (hsub hp_cyc hself_mem)

end TreeSpec
end Paper3
