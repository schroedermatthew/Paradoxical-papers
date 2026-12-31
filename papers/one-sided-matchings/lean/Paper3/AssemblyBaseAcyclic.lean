import Paper3.AssemblyBaseOld

/-!
# Paper 3, §7.1: Full acyclicity `isForestFamily_baseM` of the base forest family
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssembly

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-- **§7.1**: The base forest `baseM` (old forests + terminal-to-`R` leaves + central minimal forest)
is an `IsForestFamily`! -/
theorem isForestFamily_baseM {P : Type} [TopologicalSpace P] (L_Q : P ≃ₜ P)
    (haper : ∀ (q : P) (n : ℕ), 0 < n → L_Q^[n] q ≠ q) :
    IsForestFamily (baseM hd hm aT0 aT1 aU0 aU1 g L_Q) := by
  let M := baseM hd hm aT0 aT1 aU0 aU1 g L_Q
  intro w hwne hwred x hx hfix
  rcases x with xOld | (((tR1 | tR0) | (tJ0 | tJ1)) | q)
  · exact isForestFamily_baseM_old hd hm aT0 aT1 aU0 aU1 g L_Q w hwne hwred xOld hx hfix
  · -- Starting at `R₁`: first letter MUST be `(term0, true)` and last letter MUST be `(term0, false)`!
    cases w with
    | nil => exact hwne rfl
    | cons ℓ₁ rest =>
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ₁) (wordMap M rest) _).mp hx
      have hℓ1 : ℓ₁ = (BaseIdx.term0, true) := baseM_leaf_R1 hd hm aT0 aT1 aU0 aU1 g L_Q ℓ₁ tR1 h1.1
      subst hℓ1
      have hst1 : ((stepMap M (BaseIdx.term0, true)).equiv ⟨_, h1.1⟩).1 =
          (embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun tR1 :=
        ClopenEmb.matching_symm_apply (embOld0 ..) (embR1 ..) _ _ _ (Homeomorph.refl _) ⟨tR1, trivial⟩ h1.1
      have hrest_ne : rest ≠ [] := by
        intro hr; subst hr
        have : ((wordMap M [(BaseIdx.term0, true)]).equiv ⟨_, hx⟩).1 = (embOld0 ..).toFun tR1 := hst1
        rw [this] at hfix; rcases tR1 with t | t <;> cases hfix
      let mid := rest.dropLast
      let ℓ_last := rest.getLast hrest_ne
      have hrest_eq : rest = mid ++ [ℓ_last] := (List.dropLast_append_getLast hrest_ne).symm
      have hdom_r : (embOld0 hd hm aT0 aT1 aU0 aU1 g).toFun tR1 ∈ (wordMap M (mid ++ [ℓ_last])).dom.1 :=
        hrest_eq ▸ (hst1 ▸ h1.2)
      have hmid_dom : (embOld0 ..).toFun tR1 ∈ (wordMap M mid).dom.1 :=
        ((wordMap_append_dom M mid [ℓ_last] _).mp hdom_r).1
      have hlast_dom : ((wordMap M mid).equiv ⟨_, hmid_dom⟩).1 ∈ (stepMap M ℓ_last).dom.1 :=
        ((ClopenPartialMap.mem_trans_dom _ _ _).mp ((wordMap_append_dom M mid [ℓ_last] _).mp hdom_r).2).1
      have hlast_end : ((stepMap M ℓ_last).equiv ⟨_, hlast_dom⟩).1 = (embR1 hd hm aT0 aT1 aU0 aU1 g).toFun tR1 := by
        have happ := wordMap_append_apply M mid [ℓ_last] hdom_r
        have htot : ((wordMap M (mid ++ [ℓ_last])).equiv ⟨_, hdom_r⟩).1 = (embR1 ..).toFun tR1 := by
          have hcast : ∀ u₁ u₂, u₁ = u₂ →
              ∀ (ha : (embOld0 ..).toFun tR1 ∈ (wordMap M u₁).dom.1)
                (hb : (embOld0 ..).toFun tR1 ∈ (wordMap M u₂).dom.1),
                ((wordMap M u₁).equiv ⟨_, ha⟩).1 = ((wordMap M u₂).equiv ⟨_, hb⟩).1 := by
            rintro _ _ rfl _ _; rfl
          rw [hcast _ _ hrest_eq.symm hdom_r (hst1 ▸ h1.2)]
          have hsub : (⟨(embOld0 ..).toFun tR1, hst1 ▸ h1.2⟩ : (wordMap M rest).dom.1) =
              ⟨((stepMap M (BaseIdx.term0, true)).equiv ⟨_, h1.1⟩).1, h1.2⟩ := Subtype.ext hst1.symm
          rw [hsub]; exact hfix
        rw [htot] at happ; exact happ.symm
      obtain ⟨hinv_dom, hinv_eq⟩ := stepMap_inv_apply M ℓ_last hlast_dom
      have hlast_inv : invLetter ℓ_last = (BaseIdx.term0, true) := baseM_leaf_R1 hd hm aT0 aT1 aU0 aU1 g L_Q _ tR1 (hlast_end ▸ hinv_dom)
      have hℓ_last : ℓ_last = (BaseIdx.term0, false) := by
        rcases ℓ_last with ⟨a, b⟩
        simp only [invLetter, Prod.mk.injEq] at hlast_inv
        refine Prod.ext hlast_inv.1 ?_
        cases b
        · rfl
        · exact absurd hlast_inv.2 (by decide)
      have hmid_ne : mid ≠ [] := by
        intro hm; have hr1 : rest = [(BaseIdx.term0, false)] := by rw [hrest_eq, hm, hℓ_last]; rfl
        rw [hr1] at hwred; exact hwred.1 rfl
      have hred_mid : IsReduced mid := by
        have hred_r : IsReduced rest := by cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => exact hwred.2
        rw [hrest_eq] at hred_r
        exact isReduced_take hred_r mid.length |> fun h => by rwa [List.take_left' rfl] at h
      have hmid_fix : ((wordMap M mid).equiv ⟨_, hmid_dom⟩).1 = (embOld0 ..).toFun tR1 := by
        have hcast : ∀ a b, a = b →
            ∀ (ha : (embR1 ..).toFun tR1 ∈ (stepMap M a).dom.1)
              (hb : (embR1 ..).toFun tR1 ∈ (stepMap M b).dom.1),
              ((stepMap M a).equiv ⟨_, ha⟩).1 = ((stepMap M b).equiv ⟨_, hb⟩).1 := by
          rintro _ _ rfl _ _; rfl
        have hdom_i : (embR1 ..).toFun tR1 ∈ (stepMap M (invLetter ℓ_last)).dom.1 := hlast_end ▸ hinv_dom
        have hsub : (⟨(embR1 ..).toFun tR1, hdom_i⟩ : (stepMap M (invLetter ℓ_last)).dom.1) = ⟨_, hinv_dom⟩ :=
          Subtype.ext hlast_end.symm
        calc ((wordMap M mid).equiv ⟨_, hmid_dom⟩).1
            = ((stepMap M (invLetter ℓ_last)).equiv ⟨_, hinv_dom⟩).1 := hinv_eq.symm
          _ = ((stepMap M (invLetter ℓ_last)).equiv ⟨_, hdom_i⟩).1 :=
              congrArg (fun z => ((stepMap M (invLetter ℓ_last)).equiv z).1) hsub.symm
          _ = ((stepMap M (BaseIdx.term0, true)).equiv ⟨_, h1.1⟩).1 := hcast _ _ hlast_inv hdom_i h1.1
          _ = (embOld0 ..).toFun tR1 := hst1
      rcases tR1 with xT | xU
      · exact isForestFamily_baseM_old hd hm aT0 aT1 aU0 aU1 g L_Q mid hmid_ne hred_mid (Sum.inl (Sum.inl xT.1)) hmid_dom hmid_fix
      · exact isForestFamily_baseM_old hd hm aT0 aT1 aU0 aU1 g L_Q mid hmid_ne hred_mid (Sum.inr (Sum.inl xU.1)) hmid_dom hmid_fix
  · -- Starting at `R₀`: identical leaf argument with `(term1, false)` and `(term1, true)`!
    cases w with
    | nil => exact hwne rfl
    | cons ℓ₁ rest =>
      have h1 := (ClopenPartialMap.mem_trans_dom (stepMap M ℓ₁) (wordMap M rest) _).mp hx
      have hℓ1 : ℓ₁ = (BaseIdx.term1, false) := baseM_leaf_R0 hd hm aT0 aT1 aU0 aU1 g L_Q ℓ₁ tR0 h1.1
      subst hℓ1
      have hst1 : ((stepMap M (BaseIdx.term1, false)).equiv ⟨_, h1.1⟩).1 =
          (embOld1 hd hm aT0 aT1 aU0 aU1 g).toFun tR0 :=
        ClopenEmb.matching_apply (embR0 ..) (embOld1 ..) ⟨Set.univ, isClopen_univ⟩ ⟨Set.univ, isClopen_univ⟩
          (M BaseIdx.term1).disj (Homeomorph.refl _) ⟨tR0, trivial⟩ h1.1
      have hrest_ne : rest ≠ [] := by
        intro hr; subst hr
        have : ((wordMap M [(BaseIdx.term1, false)]).equiv ⟨_, hx⟩).1 = (embOld1 ..).toFun tR0 := hst1
        rw [this] at hfix; rcases tR0 with t | t <;> cases hfix
      let mid := rest.dropLast
      let ℓ_last := rest.getLast hrest_ne
      have hrest_eq : rest = mid ++ [ℓ_last] := (List.dropLast_append_getLast hrest_ne).symm
      have hdom_r : (embOld1 ..).toFun tR0 ∈ (wordMap M (mid ++ [ℓ_last])).dom.1 :=
        hrest_eq ▸ (hst1 ▸ h1.2)
      have hmid_dom : (embOld1 ..).toFun tR0 ∈ (wordMap M mid).dom.1 :=
        ((wordMap_append_dom M mid [ℓ_last] _).mp hdom_r).1
      have hlast_dom : ((wordMap M mid).equiv ⟨_, hmid_dom⟩).1 ∈ (stepMap M ℓ_last).dom.1 :=
        ((ClopenPartialMap.mem_trans_dom _ _ _).mp ((wordMap_append_dom M mid [ℓ_last] _).mp hdom_r).2).1
      have hlast_end : ((stepMap M ℓ_last).equiv ⟨_, hlast_dom⟩).1 = (embR0 ..).toFun tR0 := by
        have happ := wordMap_append_apply M mid [ℓ_last] hdom_r
        have htot : ((wordMap M (mid ++ [ℓ_last])).equiv ⟨_, hdom_r⟩).1 = (embR0 ..).toFun tR0 := by
          have hcast : ∀ u₁ u₂, u₁ = u₂ →
              ∀ (ha : (embOld1 ..).toFun tR0 ∈ (wordMap M u₁).dom.1)
                (hb : (embOld1 ..).toFun tR0 ∈ (wordMap M u₂).dom.1),
                ((wordMap M u₁).equiv ⟨_, ha⟩).1 = ((wordMap M u₂).equiv ⟨_, hb⟩).1 := by
            rintro _ _ rfl _ _; rfl
          rw [hcast _ _ hrest_eq.symm hdom_r (hst1 ▸ h1.2)]
          have hsub : (⟨(embOld1 ..).toFun tR0, hst1 ▸ h1.2⟩ : (wordMap M rest).dom.1) =
              ⟨((stepMap M (BaseIdx.term1, false)).equiv ⟨_, h1.1⟩).1, h1.2⟩ := Subtype.ext hst1.symm
          rw [hsub]; exact hfix
        rw [htot] at happ; exact happ.symm
      obtain ⟨hinv_dom, hinv_eq⟩ := stepMap_inv_apply M ℓ_last hlast_dom
      have hlast_inv : invLetter ℓ_last = (BaseIdx.term1, false) := baseM_leaf_R0 hd hm aT0 aT1 aU0 aU1 g L_Q _ tR0 (hlast_end ▸ hinv_dom)
      have hℓ_last : ℓ_last = (BaseIdx.term1, true) := by
        rcases ℓ_last with ⟨a, b⟩
        simp only [invLetter, Prod.mk.injEq] at hlast_inv
        refine Prod.ext hlast_inv.1 ?_
        cases b
        · exact absurd hlast_inv.2 (by decide)
        · rfl
      have hmid_ne : mid ≠ [] := by
        intro hm; have hr1 : rest = [(BaseIdx.term1, true)] := by rw [hrest_eq, hm, hℓ_last]; rfl
        rw [hr1] at hwred; exact hwred.1 rfl
      have hred_mid : IsReduced mid := by
        have hred_r : IsReduced rest := by cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => exact hwred.2
        rw [hrest_eq] at hred_r
        exact isReduced_take hred_r mid.length |> fun h => by rwa [List.take_left' rfl] at h
      have hmid_fix : ((wordMap M mid).equiv ⟨_, hmid_dom⟩).1 = (embOld1 ..).toFun tR0 := by
        have hcast : ∀ a b, a = b →
            ∀ (ha : (embR0 ..).toFun tR0 ∈ (stepMap M a).dom.1)
              (hb : (embR0 ..).toFun tR0 ∈ (stepMap M b).dom.1),
              ((stepMap M a).equiv ⟨_, ha⟩).1 = ((stepMap M b).equiv ⟨_, hb⟩).1 := by
          rintro _ _ rfl _ _; rfl
        have hdom_i : (embR0 ..).toFun tR0 ∈ (stepMap M (invLetter ℓ_last)).dom.1 := hlast_end ▸ hinv_dom
        have hsub : (⟨(embR0 ..).toFun tR0, hdom_i⟩ : (stepMap M (invLetter ℓ_last)).dom.1) = ⟨_, hinv_dom⟩ :=
          Subtype.ext hlast_end.symm
        calc ((wordMap M mid).equiv ⟨_, hmid_dom⟩).1
            = ((stepMap M (invLetter ℓ_last)).equiv ⟨_, hinv_dom⟩).1 := hinv_eq.symm
          _ = ((stepMap M (invLetter ℓ_last)).equiv ⟨_, hdom_i⟩).1 :=
              congrArg (fun z => ((stepMap M (invLetter ℓ_last)).equiv z).1) hsub.symm
          _ = ((stepMap M (BaseIdx.term1, false)).equiv ⟨_, h1.1⟩).1 := hcast _ _ hlast_inv hdom_i h1.1
          _ = (embOld1 ..).toFun tR0 := hst1
      rcases tR0 with xT | xU
      · exact isForestFamily_baseM_old hd hm aT0 aT1 aU0 aU1 g L_Q mid hmid_ne hred_mid (Sum.inl (Sum.inr xT.1)) hmid_dom hmid_fix
      · exact isForestFamily_baseM_old hd hm aT0 aT1 aU0 aU1 g L_Q mid hmid_ne hred_mid (Sum.inr (Sum.inr xU.1)) hmid_dom hmid_fix
  · -- Starting at `J₀`: impossible!
    cases w with
    | nil => exact hwne rfl
    | cons ℓ _ => exact baseM_no_J0 hd hm aT0 aT1 aU0 aU1 g L_Q ℓ tJ0 ((ClopenPartialMap.mem_trans_dom _ _ _).mp hx).1
  · -- Starting at `J₁`: impossible!
    cases w with
    | nil => exact hwne rfl
    | cons ℓ _ => exact baseM_no_J1 hd hm aT0 aT1 aU0 aU1 g L_Q ℓ tJ1 ((ClopenPartialMap.mem_trans_dom _ _ _).mp hx).1
  · exact isForestFamily_baseM_centerQ hd hm aT0 aT1 aU0 aU1 g L_Q haper w hwne hwred q hx hfix

end ConcreteAssembly
end Assembly
end Paper3
