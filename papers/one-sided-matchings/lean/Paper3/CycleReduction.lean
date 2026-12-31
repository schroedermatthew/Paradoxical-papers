import Paper3.PresentedForest

/-!
# Paper 3, Appendix B.1: Cyclically reduced closed walks and cell-deletion transport

Proves `exists_cyclically_reduced_fix`, `rotate_cyclically_reduced_fix`, and transport of
word maps between `extendM` and `deleteCellM`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

theorem exists_cyclically_reduced_fix {X ι : Type*} [TopologicalSpace X]
    (M : ι → NamedMatching X) {w : List (ι × Bool)} (hne : w ≠ []) (hred : IsReduced w)
    {x : X} (hx : x ∈ (wordMap M w).dom.1) (hfix : ((wordMap M w).equiv ⟨x, hx⟩).1 = x) :
    ∃ (w' : List (ι × Bool)) (x' : X) (hx' : x' ∈ (wordMap M w').dom.1),
      w' ≠ [] ∧ w'.length ≤ w.length ∧ IsReduced w' ∧
      ((wordMap M w').equiv ⟨x', hx'⟩).1 = x' ∧
      (∀ a b, w'.head? = some a → w'.getLast? = some b → a ≠ invLetter b) ∧
      (w'.length = w.length → ∀ a b, w.head? = some a → w.getLast? = some b → a ≠ invLetter b) ∧
      (∀ (k : ℕ) (hk : k < w'.length), ∃ (j : ℕ) (hj : j < w.length),
        w'[k] = w[j] ∧
        ((wordMap M (w'.take k)).equiv ⟨x', ((wordMap_append_dom M (w'.take k) (w'.drop k) x').mp
          (by rwa [List.take_append_drop])).1⟩).1 =
        ((wordMap M (w.take j)).equiv ⟨x, ((wordMap_append_dom M (w.take j) (w.drop j) x).mp
          (by rwa [List.take_append_drop])).1⟩).1) := by
  -- Induct on `w.length` using strong induction!
  suffices ∀ n (w : List (ι × Bool)), w.length = n → w ≠ [] → IsReduced w →
      ∀ (x : X) (hx : x ∈ (wordMap M w).dom.1), ((wordMap M w).equiv ⟨x, hx⟩).1 = x →
      ∃ (w' : List (ι × Bool)) (x' : X) (hx' : x' ∈ (wordMap M w').dom.1),
        w' ≠ [] ∧ w'.length ≤ w.length ∧ IsReduced w' ∧
        ((wordMap M w').equiv ⟨x', hx'⟩).1 = x' ∧
        (∀ a b, w'.head? = some a → w'.getLast? = some b → a ≠ invLetter b) ∧
        (w'.length = w.length → ∀ a b, w.head? = some a → w.getLast? = some b → a ≠ invLetter b) ∧
        (∀ (k : ℕ) (hk : k < w'.length), ∃ (j : ℕ) (hj : j < w.length),
          w'[k] = w[j] ∧
          ((wordMap M (w'.take k)).equiv ⟨x', ((wordMap_append_dom M (w'.take k) (w'.drop k) x').mp
            (by rwa [List.take_append_drop])).1⟩).1 =
          ((wordMap M (w.take j)).equiv ⟨x, ((wordMap_append_dom M (w.take j) (w.drop j) x).mp
            (by rwa [List.take_append_drop])).1⟩).1) by
    exact this w.length w rfl hne hred x hx hfix
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hne hred x hx hfix
    by_cases hcyc : ∀ a b, w.head? = some a → w.getLast? = some b → a ≠ invLetter b
    · exact ⟨w, x, hx, hne, le_rfl, hred, hfix, hcyc, fun _ => hcyc, fun k hk => ⟨k, hk, rfl, rfl⟩⟩
    · push Not at hcyc
      rcases hcyc with ⟨a, b, ha, hb, hab⟩
      cases w with
      | nil => exact (hne rfl).elim
      | cons a0 rest =>
        simp only [List.head?_cons, Option.some.injEq] at ha
        subst ha
        cases rest with
        | nil =>
          -- length 1: `a0 = invLetter a0` is impossible (`ba = !ba`)!
          simp only [List.getLast?_singleton, Option.some.injEq] at hb
          subst hb
          rcases a0 with ⟨i0, b0⟩; cases b0 <;> simp [invLetter] at hab
        | cons c rest' =>
          -- `rest = c :: rest'` has length ≥ 1; peel off its last element `b`!
          have hne_r : c :: rest' ≠ [] := List.cons_ne_nil _ _
          have hsplit : c :: rest' = (c :: rest').dropLast ++ [(c :: rest').getLast hne_r] :=
            (List.dropLast_append_getLast hne_r).symm
          have hlast_eq : (c :: rest').getLast hne_r = b := by
            have h1 : (a0 :: c :: rest').getLast? = (c :: rest').getLast? := by simp
            rw [h1, List.getLast?_eq_some_getLast hne_r] at hb
            exact Option.some.inj hb
          rw [hlast_eq] at hsplit
          let mid := (c :: rest').dropLast
          have hweq : a0 :: c :: rest' = [a0] ++ mid ++ [b] := by
            rw [List.singleton_append, List.cons_append, ← hsplit]
          have hmid_ne : mid ≠ [] := by
            intro hemp
            have hsp : c :: rest' = mid ++ [b] := hsplit
            rw [hemp, List.nil_append] at hsp
            have hcb : c = b := by
              have := congrArg List.head? hsp; simpa using this
            have hnot : c ≠ invLetter a0 := hred.1
            have : b = invLetter a0 := by
              rcases a0 with ⟨i1, b1⟩; rcases b with ⟨i2, b2⟩
              simp only [invLetter, Prod.mk.injEq] at hab ⊢
              exact ⟨hab.1.symm, by cases b1 <;> cases b2 <;> simp at hab ⊢⟩
            exact hnot (hcb.trans this)
          have hmid_red : IsReduced mid := by
            have h1 : mid = (c :: rest').take mid.length := by
              simp [mid, List.dropLast_eq_take]
            rw [h1]
            exact isReduced_take hred.2 mid.length
          have hmid_len : mid.length < n := by
            have h1 : (a0 :: c :: rest').length = mid.length + 2 := by
              rw [hweq]; simp
            omega
          -- Follow `x` across `a0` to `y`, then across `mid` back to `y`!
          have hx1 := (ClopenPartialMap.mem_trans_dom (stepMap M a0) (wordMap M (c :: rest')) x).mp hx
          let y : X := ((stepMap M a0).equiv ⟨x, hx1.1⟩).1
          have hy_rest : y ∈ (wordMap M (mid ++ [b])).dom.1 := by
            rw [← hsplit]; exact hx1.2
          have hy_mid := (wordMap_append_dom M mid [b] y).mp hy_rest
          have hmid_fix : ((wordMap M mid).equiv ⟨y, hy_mid.1⟩).1 = y := by
            have hfull : ((wordMap M [b]).equiv ⟨((wordMap M mid).equiv ⟨y, hy_mid.1⟩).1, hy_mid.2⟩).1 = x := by
              have h1 := wordMap_append_apply M mid [b] hy_rest
              rw [← h1]
              have hcast : ∀ (u : List (ι × Bool)) (hu : u = c :: rest') (hy : y ∈ (wordMap M u).dom.1),
                  ((wordMap M u).equiv ⟨y, hy⟩).1 = ((wordMap M (c :: rest')).equiv ⟨y, hx1.2⟩).1 := by
                rintro _ rfl _; rfl
              exact (hcast _ hsplit.symm hy_rest).trans hfix
            -- `b` maps `z = mid(y)` to `x`, while `a0 = invLetter b` maps `x` to `y`, so `z = y`!
            have hz_dom := (ClopenPartialMap.mem_trans_dom (stepMap M b) (ClopenPartialMap.refl X)
              ((wordMap M mid).equiv ⟨y, hy_mid.1⟩).1).mp hy_mid.2
            obtain ⟨hx_inv, hback⟩ := stepMap_inv_apply M b hz_dom.1
            have hx_inv_eq : ((stepMap M b).equiv ⟨_, hz_dom.1⟩).1 = x := hfull
            have hstep_eq : ((stepMap M (invLetter b)).equiv ⟨x, hx_inv_eq ▸ hx_inv⟩).1 = y := by
              have hcast : ∀ (ℓ₁ ℓ₂ : ι × Bool) (hℓ : ℓ₁ = ℓ₂)
                  (h1 : x ∈ (stepMap M ℓ₁).dom.1) (h2 : x ∈ (stepMap M ℓ₂).dom.1),
                  ((stepMap M ℓ₁).equiv ⟨x, h1⟩).1 = ((stepMap M ℓ₂).equiv ⟨x, h2⟩).1 := by
                rintro _ _ rfl _ _; rfl
              exact hcast _ _ hab.symm _ hx1.1
            have harg : (⟨x, hx_inv_eq ▸ hx_inv⟩ : (stepMap M (invLetter b)).dom.1) =
                ⟨((stepMap M b).equiv ⟨_, hz_dom.1⟩).1, hx_inv⟩ := Subtype.ext hx_inv_eq.symm
            exact ((congrArg (fun z => ((stepMap M (invLetter b)).equiv z).1) harg).trans hback).symm.trans hstep_eq
          obtain ⟨w', x', hx', hw'ne, hw'len, hw'red, hw'fix, hw'cyc, _, hw'vis⟩ :=
            ih mid.length hmid_len mid rfl hmid_ne hmid_red y hy_mid.1 hmid_fix
          refine ⟨w', x', hx', hw'ne, by omega, hw'red, hw'fix, hw'cyc, fun hEq => by omega, fun k hk => ?_⟩
          obtain ⟨j, hj, hwk, hpos⟩ := hw'vis k hk
          have hclen : (c :: rest').length = mid.length + 1 := by rw [hsplit]; simp [mid]
          have hj1 : j + 1 < (a0 :: c :: rest').length := by
            have : (a0 :: c :: rest').length = mid.length + 2 := by rw [hweq]; simp
            omega
          refine ⟨j + 1, hj1, ?_, ?_⟩
          · rw [hwk]
            have h1 : (a0 :: c :: rest')[j + 1] = (c :: rest')[j]'(by rw [hclen]; omega) := rfl
            rw [h1]
            have hcast : ∀ (u : List (ι × Bool)) (hu : u = mid ++ [b]) (hju : j < u.length),
                u[j]'hju = (mid ++ [b])[j]'(hu ▸ hju) := by rintro _ rfl _; rfl
            rw [hcast (c :: rest') hsplit (by rw [hclen]; omega), List.getElem_append_left hj]
          · rw [hpos]
            have htake : (a0 :: c :: rest').take (j + 1) = a0 :: mid.take j := by
              simp only [List.take_succ_cons]; congr 1
              rw [hsplit, List.take_append_of_le_length hj.le]
            have hdom_a : x ∈ (wordMap M (a0 :: mid.take j)).dom.1 := by
              rw [wordMap, ClopenPartialMap.mem_trans_dom]
              exact ⟨hx1.1, ((wordMap_append_dom M (mid.take j) (mid.drop j) y).mp
                (by rw [List.take_append_drop]; exact hy_mid.1)).1⟩
            have hpos_eq : ((wordMap M (a0 :: mid.take j)).equiv ⟨x, hdom_a⟩).1 =
              ((wordMap M (mid.take j)).equiv ⟨y, ((wordMap_append_dom M (mid.take j) (mid.drop j) y).mp
                (by rw [List.take_append_drop]; exact hy_mid.1)).1⟩).1 := rfl
            rw [← hpos_eq]
            have hcast : ∀ (u₁ u₂ : List (ι × Bool)) (hu : u₁ = u₂)
                (h1 : x ∈ (wordMap M u₁).dom.1) (h2 : x ∈ (wordMap M u₂).dom.1),
                ((wordMap M u₁).equiv ⟨x, h1⟩).1 = ((wordMap M u₂).equiv ⟨x, h2⟩).1 := by
              rintro _ _ rfl _ _; rfl
            exact hcast _ _ htake.symm _ _

/-- Helper: if `g₁, g₂ : A ≃ₜ B` agree on a set `S ⊆ A` (meaning `∀ x ∈ S, g₁ x = g₂ x`)
and a word walk in `extendM M A B hAB g₁` only traverses `none`-edges whose `A`-endpoint lies in `S`,
then the exact same walk is valid with the exact same vertices in `extendM M A B hAB g₂`! -/
theorem wordMap_congr_extendM {X ι : Type*} [TopologicalSpace X]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    {g₁ g₂ : A.1 ≃ₜ B.1} {S : Set A.1} (hagree : ∀ a ∈ S, g₁ a = g₂ a)
    (w : List (Option ι × Bool)) {x : X} (hx : x ∈ (wordMap (extendM M A B hAB g₁) w).dom.1)
    (hsteps : ∀ (k : ℕ) (hk : k < w.length),
      let pos := ((wordMap (extendM M A B hAB g₁) (w.take k)).equiv
        ⟨x, ((wordMap_append_dom _ (w.take k) (w.drop k) x).mp (by rwa [List.take_append_drop])).1⟩).1
      (∀ (ha : pos ∈ A.1), w[k] = (none, false) → ⟨pos, ha⟩ ∈ S) ∧
      (∀ (hb : pos ∈ B.1), w[k] = (none, true) → g₁.symm ⟨pos, hb⟩ ∈ S)) :
    ∃ hx₂ : x ∈ (wordMap (extendM M A B hAB g₂) w).dom.1,
      ((wordMap (extendM M A B hAB g₂) w).equiv ⟨x, hx₂⟩).1 =
        ((wordMap (extendM M A B hAB g₁) w).equiv ⟨x, hx⟩).1 := by
  induction w generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons ℓ rest ih =>
    have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g₁) ℓ)
      (wordMap (extendM M A B hAB g₁) rest) x).mp hx
    have h0 := hsteps 0 (Nat.zero_lt_succ _)
    have hstep_agree : ∃ hx' : x ∈ (stepMap (extendM M A B hAB g₂) ℓ).dom.1,
        ((stepMap (extendM M A B hAB g₂) ℓ).equiv ⟨x, hx'⟩).1 =
          ((stepMap (extendM M A B hAB g₁) ℓ).equiv ⟨x, h1.1⟩).1 := by
      rcases ℓ with ⟨_ | i, _ | _⟩
      · refine ⟨h1.1, ?_⟩
        exact congrArg Subtype.val (hagree ⟨x, h1.1⟩ (h0.1 h1.1 rfl)).symm
      · refine ⟨h1.1, ?_⟩
        have hS : g₁.symm ⟨x, h1.1⟩ ∈ S := h0.2 h1.1 rfl
        have hEq : g₂ (g₁.symm ⟨x, h1.1⟩) = ⟨x, h1.1⟩ :=
          (hagree _ hS).symm.trans (g₁.apply_symm_apply _)
        exact congrArg Subtype.val ((g₂.symm_apply_eq).mpr hEq.symm)
      · exact ⟨h1.1, rfl⟩
      · exact ⟨h1.1, rfl⟩
    obtain ⟨hx', hstep_eq⟩ := hstep_agree
    obtain ⟨hrest₂, hrest_eq⟩ := ih h1.2 (fun k hk => by
      have hk1 := hsteps (k + 1) (Nat.succ_lt_succ hk)
      exact hk1)
    have hx₂ : x ∈ (wordMap (extendM M A B hAB g₂) (ℓ :: rest)).dom.1 :=
      (ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨hx', hstep_eq.symm ▸ hrest₂⟩
    refine ⟨hx₂, ?_⟩
    change ((wordMap (extendM M A B hAB g₂) rest).equiv
      ⟨((stepMap (extendM M A B hAB g₂) ℓ).equiv ⟨x, hx'⟩).1, _⟩).1 = _
    have harg : (⟨((stepMap (extendM M A B hAB g₂) ℓ).equiv ⟨x, hx'⟩).1,
        ((ClopenPartialMap.mem_trans_dom _ _ _).mp hx₂).2⟩ :
        (wordMap (extendM M A B hAB g₂) rest).dom.1) =
        ⟨((stepMap (extendM M A B hAB g₁) ℓ).equiv ⟨x, h1.1⟩).1, hrest₂⟩ :=
      Subtype.ext hstep_eq
    exact (congrArg (fun z => ((wordMap (extendM M A B hAB g₂) rest).equiv z).1) harg).trans hrest_eq

/-- Helper: any word walk in `extendM M A B hAB g` whose `none`-steps never use `U ↔ g '' U`
is valid with the exact same result in `deleteCellM M A B hAB g U`, and conversely every walk
in `deleteCellM` is valid with the exact same result in `extendM`! -/
theorem wordMap_deleteCellM_to_extendM {X ι : Type*} [TopologicalSpace X]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (g : A.1 ≃ₜ B.1) (U : {S : Set A.1 // IsClopen S})
    (w : List (Option ι × Bool)) {x : X}
    (hx : x ∈ (wordMap (deleteCellM M A B hAB g U) w).dom.1) :
    ∃ hx' : x ∈ (wordMap (extendM M A B hAB g) w).dom.1,
      ((wordMap (extendM M A B hAB g) w).equiv ⟨x, hx'⟩).1 =
        ((wordMap (deleteCellM M A B hAB g U) w).equiv ⟨x, hx⟩).1 := by
  induction w generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons ℓ rest ih =>
    have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (deleteCellM M A B hAB g U) ℓ)
      (wordMap (deleteCellM M A B hAB g U) rest) x).mp hx
    have hstep : ∃ hx' : x ∈ (stepMap (extendM M A B hAB g) ℓ).dom.1,
        ((stepMap (extendM M A B hAB g) ℓ).equiv ⟨x, hx'⟩).1 =
          ((stepMap (deleteCellM M A B hAB g U) ℓ).equiv ⟨x, h1.1⟩).1 := by
      rcases ℓ with ⟨_ | i, _ | _⟩
      · rcases h1.1 with ⟨a, _, rfl⟩; exact ⟨a.2, rfl⟩
      · rcases h1.1 with ⟨b, _, rfl⟩; exact ⟨b.2, rfl⟩
      · exact ⟨h1.1, rfl⟩
      · exact ⟨h1.1, rfl⟩
    obtain ⟨hx', hseq⟩ := hstep
    obtain ⟨hr', hreq⟩ := ih h1.2
    refine ⟨(ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨hx', hseq.symm ▸ hr'⟩, ?_⟩
    change ((wordMap (extendM M A B hAB g) rest).equiv ⟨_, _⟩).1 = _
    have harg : (⟨((stepMap (extendM M A B hAB g) ℓ).equiv ⟨x, hx'⟩).1, hseq.symm ▸ hr'⟩ :
        (wordMap (extendM M A B hAB g) rest).dom.1) = ⟨_, hr'⟩ := Subtype.ext hseq
    exact (congrArg (fun z => ((wordMap (extendM M A B hAB g) rest).equiv z).1) harg).trans hreq

theorem wordMap_extendM_to_deleteCellM {X ι : Type*} [TopologicalSpace X]
    (M : ι → NamedMatching X) (A B : {S : Set X // IsClopen S}) (hAB : Disjoint A.1 B.1)
    (g : A.1 ≃ₜ B.1) (U : {S : Set A.1 // IsClopen S})
    (w : List (Option ι × Bool)) {x : X}
    (hx : x ∈ (wordMap (extendM M A B hAB g) w).dom.1)
    (havoid : ∀ (k : ℕ) (hk : k < w.length),
      let pos := ((wordMap (extendM M A B hAB g) (w.take k)).equiv
        ⟨x, ((wordMap_append_dom _ (w.take k) (w.drop k) x).mp (by rwa [List.take_append_drop])).1⟩).1
      (∀ (ha : pos ∈ A.1), w[k] = (none, false) → ⟨pos, ha⟩ ∉ U.1) ∧
      (∀ (hb : pos ∈ B.1), w[k] = (none, true) → ⟨pos, hb⟩ ∉ g '' U.1)) :
    ∃ hx' : x ∈ (wordMap (deleteCellM M A B hAB g U) w).dom.1,
      ((wordMap (deleteCellM M A B hAB g U) w).equiv ⟨x, hx'⟩).1 =
        ((wordMap (extendM M A B hAB g) w).equiv ⟨x, hx⟩).1 := by
  induction w generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons ℓ rest ih =>
    have h1 := (ClopenPartialMap.mem_trans_dom (stepMap (extendM M A B hAB g) ℓ)
      (wordMap (extendM M A B hAB g) rest) x).mp hx
    have h0 := havoid 0 (Nat.zero_lt_succ _)
    have hstep : ∃ hx' : x ∈ (stepMap (deleteCellM M A B hAB g U) ℓ).dom.1,
        ((stepMap (deleteCellM M A B hAB g U) ℓ).equiv ⟨x, hx'⟩).1 =
          ((stepMap (extendM M A B hAB g) ℓ).equiv ⟨x, h1.1⟩).1 := by
      rcases ℓ with ⟨_ | i, _ | _⟩
      · exact ⟨⟨⟨x, h1.1⟩, h0.1 h1.1 rfl, rfl⟩, rfl⟩
      · exact ⟨⟨⟨x, h1.1⟩, h0.2 h1.1 rfl, rfl⟩, rfl⟩
      · exact ⟨h1.1, rfl⟩
      · exact ⟨h1.1, rfl⟩
    obtain ⟨hx', hseq⟩ := hstep
    obtain ⟨hr', hreq⟩ := ih h1.2 (fun k hk => havoid (k + 1) (Nat.succ_lt_succ hk))
    refine ⟨(ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨hx', hseq.symm ▸ hr'⟩, ?_⟩
    change ((wordMap (deleteCellM M A B hAB g U) rest).equiv ⟨_, _⟩).1 = _
    have harg : (⟨((stepMap (deleteCellM M A B hAB g U) ℓ).equiv ⟨x, hx'⟩).1, hseq.symm ▸ hr'⟩ :
        (wordMap (deleteCellM M A B hAB g U) rest).dom.1) = ⟨_, hr'⟩ := Subtype.ext hseq
    exact (congrArg (fun z => ((wordMap (deleteCellM M A B hAB g U) rest).equiv z).1) harg).trans hreq

/-- Helper: cyclic rotation of a cyclically reduced closed walk at step `t` is again a cyclically
reduced closed walk of the exact same length traversing the exact same edges! -/
theorem rotate_cyclically_reduced_fix {X ι : Type*} [TopologicalSpace X]
    (M : ι → NamedMatching X) {w : List (ι × Bool)} (hne : w ≠ []) (hred : IsReduced w)
    (hcyc : ∀ a b, w.head? = some a → w.getLast? = some b → a ≠ invLetter b)
    {x : X} (hx : x ∈ (wordMap M w).dom.1) (hfix : ((wordMap M w).equiv ⟨x, hx⟩).1 = x)
    {t : ℕ} (ht : t < w.length) :
    let w' := w.drop t ++ w.take t
    let x' := ((wordMap M (w.take t)).equiv
      ⟨x, ((wordMap_append_dom M (w.take t) (w.drop t) x).mp (by rwa [List.take_append_drop])).1⟩).1
    ∃ hx' : x' ∈ (wordMap M w').dom.1,
      w'.length = w.length ∧ IsReduced w' ∧
      ((wordMap M w').equiv ⟨x', hx'⟩).1 = x' ∧
      (∀ a b, w'.head? = some a → w'.getLast? = some b → a ≠ invLetter b) ∧
      (w'[0]'(by simp [w']; omega) = w[t]) := by
  intro w' x'
  have hlen : w'.length = w.length := by simp [w']; omega
  have hred' : IsReduced w' := by
    by_cases ht0 : t = 0
    · subst ht0; simpa [w'] using hred
    · refine isReduced_append_of_ne (isReduced_drop hred t) (isReduced_take hred t) fun a b ha hb => ?_
      have hlast : (w.drop t).getLast? = w.getLast? := by
        have hne_d : w.drop t ≠ [] := by simp; omega
        rw [List.getLast?_eq_some_getLast hne_d, List.getLast?_eq_some_getLast hne]
        congr 1; simp [List.getLast_drop]
      have hhead : (w.take t).head? = w.head? := by
        cases w with
        | nil => exact (hne rfl).elim
        | cons c rest =>
          cases t with
          | zero => exact (ht0 rfl).elim
          | succ t' => rfl
      rw [hlast] at ha; rw [hhead] at hb
      exact hcyc b a hb ha
  have hx_split := (wordMap_append_dom M (w.take t) (w.drop t) x).mp (by rwa [List.take_append_drop])
  have hx_back : ((wordMap M (w.drop t)).equiv ⟨x', hx_split.2⟩).1 = x := by
    have h1 := wordMap_append_apply M (w.take t) (w.drop t) (by rwa [List.take_append_drop] : x ∈ (wordMap M (w.take t ++ w.drop t)).dom.1)
    rw [← h1]
    have h2 : ∀ (u : List (ι × Bool)) (hu : u = w) (hxu : x ∈ (wordMap M u).dom.1),
        ((wordMap M u).equiv ⟨x, hxu⟩).1 = ((wordMap M w).equiv ⟨x, hx⟩).1 := by
      rintro _ rfl _; rfl
    exact (h2 _ (List.take_append_drop t w) _).trans hfix
  have hx' : x' ∈ (wordMap M w').dom.1 := by
    rw [wordMap_append_dom]
    exact ⟨hx_split.2, hx_back.symm ▸ hx_split.1⟩
  have hfix' : ((wordMap M w').equiv ⟨x', hx'⟩).1 = x' := by
    rw [wordMap_append_apply]
    have harg : (⟨((wordMap M (w.drop t)).equiv ⟨x', hx_split.2⟩).1,
        ((wordMap_append_dom M (w.drop t) (w.take t) x').mp hx').2⟩ : (wordMap M (w.take t)).dom.1) =
        ⟨x, hx_split.1⟩ := Subtype.ext hx_back
    exact congrArg (fun z => ((wordMap M (w.take t)).equiv z).1) harg
  have hcyc' : ∀ a b, w'.head? = some a → w'.getLast? = some b → a ≠ invLetter b := by
    intro a b ha hb
    by_cases ht0 : t = 0
    · subst ht0; simp [w'] at ha hb; exact hcyc a b ha hb
    · have hne_d : w.drop t ≠ [] := by simp; omega
      have hne_t : w.take t ≠ [] := by simp [ht0, hne]
      have ha' : a = w[t] := by
        rw [List.head?_append_of_ne_nil _ hne_d, List.head?_eq_getElem?,
            List.getElem?_eq_getElem (by simp; omega)] at ha
        simpa using (Option.some.inj ha).symm
      have hb' : b = w[t - 1]'(by omega) := by
        rw [List.getLast?_append_of_ne_nil _ hne_t, List.getLast?_eq_some_getLast hne_t,
            List.getLast_eq_getElem] at hb
        have hlen_t : (w.take t).length = t := List.length_take_of_le ht.le
        have := (Option.some.inj hb).symm
        simpa [hlen_t] using this
      rw [ha', hb']
      -- Adjacent letters `w[t - 1]` and `w[t]` in reduced word `w` cannot be inverses!
      have hpair : ∀ (u : List (ι × Bool)), IsReduced u → ∀ k (hk : k + 1 < u.length),
          u[k + 1] ≠ invLetter (u[k]'(by omega)) := by
        intro u hu
        induction u with
        | nil => intro k hk; simp at hk
        | cons c rest ih =>
          cases rest with
          | nil => intro k hk; simp at hk
          | cons d rest' =>
            intro k hk
            cases k with
            | zero => exact hu.1
            | succ k' => exact ih hu.2 k' (by simpa using hk)
      have := hpair w hred (t - 1) (by omega)
      simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)] using this
  have h0 : w'[0]'(by rw [hlen]; omega) = w[t] := by
    have hlt : 0 < (w.drop t).length := by simp; omega
    dsimp only [w']
    rw [List.getElem_append_left hlt]
    simp
  exact ⟨hx', hlen, hred', hfix', hcyc', h0⟩

theorem wordMap_cast {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    {u v : List (ι × Bool)} (huv : u = v) {x : X}
    (hu : x ∈ (wordMap M u).dom.1) (hv : x ∈ (wordMap M v).dom.1) :
    ((wordMap M u).equiv ⟨x, hu⟩).1 = ((wordMap M v).equiv ⟨x, hv⟩).1 := by
  subst huv; rfl

theorem stepMap_cast {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X)
    {ℓ₁ ℓ₂ : ι × Bool} (hℓ : ℓ₁ = ℓ₂) {x : X}
    (h1 : x ∈ (stepMap M ℓ₁).dom.1) (h2 : x ∈ (stepMap M ℓ₂).dom.1) :
    ((stepMap M ℓ₁).equiv ⟨x, h1⟩).1 = ((stepMap M ℓ₂).equiv ⟨x, h2⟩).1 := by
  subst hℓ; rfl

end BaireCompletion
end Paper3
