import Paper3.ChargesOrdList

/-!
# Paper 3, §6.1: Deficit-transfer chains preserving slot balance
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-! ### §6.1: Uniform full-list law + deficit-transfer chains -/

/-- Predicate: `L` is a full ordered list (`∑ r, V r = ThreeTotal a0 a1 g`). -/
def isFullList {d p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    (L : OrdList d a0 a1 g Block) : Prop :=
  (∑ r : Fin d, visBoxVal (L.2.1 r)) = ThreeTotal a0 a1 g

/-- Predicate: `(j, L)` is an admissible non-full (deficient) ordered list at nonterminal level `j`. -/
def isDeficientPair {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type} (i : Bool)
    (j : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) : Prop :=
  j.1 < 2 * m ∧
  VisAdmissible a0 a1 g (levelSide i j) (fun r => visBoxVal (L.2.1 r)) ∧
  ¬ isFullList L

/-- Full vector placing `v` at `rZero hd`, `visBoxSub v` at `rLast hd`, and `0` elsewhere. -/
def pairLastVec {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} (v : ThreeBox a0 a1 g) :
    Fin d → ThreeBox a0 a1 g :=
  fun r => if r = rZero hd then v else if r = rLast hd then visBoxSub v else visBoxZero _

theorem sum_pairLastVec {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} (v : ThreeBox a0 a1 g) :
    (∑ r : Fin d, visBoxVal (pairLastVec hd v r)) = ThreeTotal a0 a1 g := by
  have hne := rZero_ne_rLast hd
  rw [← Finset.sum_subset (Finset.subset_univ ({rZero hd, rLast hd} : Finset (Fin d)))]
  · rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp only [pairLastVec, ↓reduceIte, Ne.symm hne]
    exact visBoxVal_add_sub v
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [pairLastVec, hr.1, hr.2]

theorem visBoxSub_visBoxSub {β : Type} {w : β → ℕ} (v : VisBox w) :
    visBoxSub (visBoxSub v) = v := by
  apply visBox_ext; funext b
  have hle : visBoxVal v b ≤ w b := visBoxVal_le v b
  simp only [visBoxVal_visBoxSub_apply]
  omega

/-- Correct a deficient ordered list `L` to a full ordered list by adding its entire deficit to
slot `rLast hd` (§6.1 Step 1). -/
def fixDeficitList {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    (L : OrdList d a0 a1 g Block) : OrdList d a0 a1 g Block :=
  let vFix : ThreeBox a0 a1 g :=
    mkVisBox (fun b => ThreeTotal a0 a1 g b - ∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (L.2.1 r) b)
      (fun _ => Nat.sub_le _ _)
  (L.1, Function.update L.2.1 (rLast hd) vFix, L.2.2)

theorem isFullList_fixDeficitList {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    {i : Bool} {j : Fin (2 * m + 1)} {L : OrdList d a0 a1 g Block}
    (hadm : VisAdmissible a0 a1 g (levelSide i j) (fun r => visBoxVal (L.2.1 r))) :
    isFullList (fixDeficitList hd L) := by
  let vFix : ThreeBox a0 a1 g :=
    mkVisBox (fun b => ThreeTotal a0 a1 g b - ∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (L.2.1 r) b)
      (fun _ => Nat.sub_le _ _)
  unfold isFullList fixDeficitList
  funext b
  simp only [Finset.sum_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (rLast hd))]
  have hrest : ∑ r ∈ Finset.univ.erase (rLast hd),
      visBoxVal (Function.update L.2.1 (rLast hd) vFix r) b =
      ∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (L.2.1 r) b :=
    Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
  change visBoxVal (Function.update L.2.1 (rLast hd) vFix (rLast hd)) b +
    ∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (Function.update L.2.1 (rLast hd) vFix r) b = _
  rw [hrest, Function.update_self, visBoxVal_mkVisBox]
  have hle : (∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (L.2.1 r) b) ≤ ThreeTotal a0 a1 g b := by
    have hsum_le : (∑ r : Fin d, visBoxVal (L.2.1 r) b) ≤ ThreeTotal a0 a1 g b := by
      rcases b with r | (r | r)
      · cases hs : levelSide i j with
        | false => have h := hadm.2; rw [hs] at h; exact (h.1 r).le
        | true => have h := hadm.2; rw [hs] at h; exact h.1 r
      · cases hs : levelSide i j with
        | false => have h := hadm.2; rw [hs] at h; exact h.2 r
        | true => have h := hadm.2; rw [hs] at h; exact (h.2 r).le
      · exact (hadm.1 r).le
    exact (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans hsum_le
  omega

/-- Swap `rZero hd` and `rLast hd` on the color and block-position permutations of `L`. -/
def swapOrdList {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    (L : OrdList d a0 a1 g Block) (V' : Fin d → ThreeBox a0 a1 g) :
    OrdList d a0 a1 g Block :=
  let τ : Equiv.Perm (Fin d) := Equiv.swap (rZero hd) (rLast hd)
  (⟨L.1.1 ∘ τ, L.1.2.comp τ.injective⟩, V', L.2.2.1, τ.trans L.2.2.2)

/-- Donor and recipient full lists at step `k ≥ 1` (`j = j₀ + k`) of the transfer chain started
by a deficient list `L` at level `j₀` (§6.1 Step 2–3). -/
def transferStepPair {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    (L : OrdList d a0 a1 g Block) (k : ℕ) :
    OrdList d a0 a1 g Block × OrdList d a0 a1 g Block :=
  let vOld := (fixDeficitList hd L).2.1 (rLast hd)
  let vNew := L.2.1 (rLast hd)
  if k % 2 = 1 then
    (swapOrdList hd L (pairLastVec hd vOld), swapOrdList hd L (pairLastVec hd vNew))
  else
    ((L.1, pairLastVec hd (visBoxSub vOld), L.2.2),
     (L.1, pairLastVec hd (visBoxSub vNew), L.2.2))

theorem isFullList_transferStepPair {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    (L : OrdList d a0 a1 g Block) (k : ℕ) :
    isFullList (transferStepPair hd L k).1 ∧ isFullList (transferStepPair hd L k).2 := by
  unfold transferStepPair isFullList
  split_ifs <;> exact ⟨sum_pairLastVec hd _, sum_pairLastVec hd _⟩

/-- Signed mass perturbation `Δ` of step size `ε` for a single deficient pair `(j₀, L)` (§6.1). -/
def transferDelta {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    (ε : ℚ) (j₀ : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block)
    (j : Fin (2 * m + 1)) (M : OrdList d a0 a1 g Block) : ℚ :=
  if j.1 < j₀.1 then 0
  else if j.1 = j₀.1 then
    (if M = L then ε else 0) - (if M = fixDeficitList hd L then ε else 0)
  else
    let pair := transferStepPair hd L (j.1 - j₀.1)
    (if M = pair.2 then ε else 0) - (if M = pair.1 then ε else 0)

/-- Exact slot-balance preservation of `transferDelta` at every interface `(j, j + 1)` (§6.1). -/
theorem transferDelta_balanced {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block E : Type} [Fintype Block]
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E) (ε : ℚ)
    (j₀ : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block)
    (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : E) :
    fwdSlotMass hd mkE (transferDelta hd ε j₀ L) j c e =
    bwdSlotMass hd mkE (transferDelta hd ε j₀ L) ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e := by
  have hne0l := rZero_ne_rLast hd
  have hdiff_sum : ∀ (slots : Finset (Fin d)) (L₁ L₂ : OrdList d a0 a1 g Block),
      (∑ M : OrdList d a0 a1 g Block, ∑ r ∈ slots,
        if M.1.1 r = c ∧ mkE (M.2.1 r) M.2.2.1 (M.2.2.2 r) = e then
          ((if M = L₂ then ε else 0) - (if M = L₁ then ε else 0))
        else 0) =
      (∑ r ∈ slots, if L₂.1.1 r = c ∧ mkE (L₂.2.1 r) L₂.2.2.1 (L₂.2.2.2 r) = e then ε else 0) -
      (∑ r ∈ slots, if L₁.1.1 r = c ∧ mkE (L₁.2.1 r) L₁.2.2.1 (L₁.2.2.2 r) = e then ε else 0) := by
    intro slots L₁ L₂
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsplit : ∀ M : OrdList d a0 a1 g Block,
        (if M.1.1 r = c ∧ mkE (M.2.1 r) M.2.2.1 (M.2.2.2 r) = e then
          ((if M = L₂ then ε else 0) - (if M = L₁ then ε else 0)) else 0) =
        (if M = L₂ then (if M.1.1 r = c ∧ mkE (M.2.1 r) M.2.2.1 (M.2.2.2 r) = e then ε else 0) else 0) -
        (if M = L₁ then (if M.1.1 r = c ∧ mkE (M.2.1 r) M.2.2.1 (M.2.2.2 r) = e then ε else 0) else 0) := by
      intro M; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single L₂]
      · simp
      · intro M _ hM; exact ite_eq_right hM
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single L₁]
      · simp
      · intro M _ hM; exact ite_eq_right hM
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hbwd_eq : bwdSlots hd (⟨j.1 + 1, Nat.succ_lt_succ hj⟩ : Fin (2 * m + 1)) = Finset.univ.erase (rLast hd) := by
    simp [bwdSlots]
  have h0in_bwd : rZero hd ∈ Finset.univ.erase (rLast hd) :=
    Finset.mem_erase.mpr ⟨hne0l, Finset.mem_univ _⟩
  by_cases hlt : j.1 < j₀.1
  · have hL : fwdSlotMass hd mkE (transferDelta hd ε j₀ L) j c e = 0 := by
      unfold fwdSlotMass transferDelta
      simp [hlt]
    by_cases heq1 : j.1 + 1 = j₀.1
    · rw [hL]; unfold bwdSlotMass transferDelta
      simp only [heq1, show ¬ j₀.1 < j₀.1 by omega, ↓reduceIte]
      rw [hdiff_sum]
      simp only [bwdSlots, show j₀.1 ≠ 0 by omega, ↓reduceIte]
      have hsame : ∑ r ∈ Finset.univ.erase (rLast hd),
          (if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then ε else 0) =
          ∑ r ∈ Finset.univ.erase (rLast hd),
          (if (fixDeficitList hd L).1.1 r = c ∧
            mkE ((fixDeficitList hd L).2.1 r) (fixDeficitList hd L).2.2.1 ((fixDeficitList hd L).2.2.2 r) = e
            then ε else 0) :=
        Finset.sum_congr rfl fun r hr => by
          have hrne : r ≠ rLast hd := (Finset.mem_erase.mp hr).1
          simp [fixDeficitList, hrne]
      rw [hsame, sub_self]
    · have hlt1 : j.1 + 1 < j₀.1 := by omega
      rw [hL]; unfold bwdSlotMass transferDelta
      simp [hlt1]
  · by_cases heq : j.1 = j₀.1
    · unfold fwdSlotMass bwdSlotMass transferDelta
      simp only [heq, ↓reduceIte, show ¬ j₀.1 < j₀.1 by omega,
        show ¬ j₀.1 + 1 < j₀.1 by omega, show j₀.1 + 1 ≠ j₀.1 by omega]
      rw [hdiff_sum, hdiff_sum]
      simp only [bwdSlots, show j₀.1 + 1 ≠ 0 by omega, ↓reduceIte]
      have hrl_in : rLast hd ∈ fwdSlots hd j := by
        unfold fwdSlots
        by_cases h0 : j.1 = 0
        · simp [h0]
        · have hne2m : j.1 ≠ 2 * m := by omega
          simp [h0, hne2m]
      have hLHS :
          (∑ r ∈ fwdSlots hd j, if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then ε else 0) -
          (∑ r ∈ fwdSlots hd j, if (fixDeficitList hd L).1.1 r = c ∧
            mkE ((fixDeficitList hd L).2.1 r) (fixDeficitList hd L).2.2.1 ((fixDeficitList hd L).2.2.2 r) = e
            then ε else 0) =
          (if L.1.1 (rLast hd) = c ∧ mkE (L.2.1 (rLast hd)) L.2.2.1 (L.2.2.2 (rLast hd)) = e then ε else 0) -
          (if L.1.1 (rLast hd) = c ∧ mkE ((fixDeficitList hd L).2.1 (rLast hd)) L.2.2.1 (L.2.2.2 (rLast hd)) = e then ε else 0) := by
        rw [← Finset.add_sum_erase _ _ hrl_in, ← Finset.add_sum_erase _ _ hrl_in]
        have hcancel : ∑ r ∈ (fwdSlots hd j).erase (rLast hd),
            (if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then ε else 0) =
            ∑ r ∈ (fwdSlots hd j).erase (rLast hd),
            (if (fixDeficitList hd L).1.1 r = c ∧
              mkE ((fixDeficitList hd L).2.1 r) (fixDeficitList hd L).2.2.1 ((fixDeficitList hd L).2.2.2 r) = e
              then ε else 0) :=
          Finset.sum_congr rfl fun r hr => by
            have hrne : r ≠ rLast hd := (Finset.mem_erase.mp hr).1
            simp [fixDeficitList, hrne]
        rw [hcancel]; exact add_sub_add_right_eq_sub _ _ _
      have hk1 : j₀.1 + 1 - j₀.1 = 1 := by omega
      rw [hLHS, hk1]
      rw [← Finset.add_sum_erase _ _ h0in_bwd, ← Finset.add_sum_erase _ _ h0in_bwd]
      have hcancelR : ∑ r ∈ (Finset.univ.erase (rLast hd)).erase (rZero hd),
          (if (transferStepPair hd L 1).2.1.1 r = c ∧
            mkE ((transferStepPair hd L 1).2.2.1 r) (transferStepPair hd L 1).2.2.2.1 ((transferStepPair hd L 1).2.2.2.2 r) = e
            then ε else 0) =
          ∑ r ∈ (Finset.univ.erase (rLast hd)).erase (rZero hd),
          (if (transferStepPair hd L 1).1.1.1 r = c ∧
            mkE ((transferStepPair hd L 1).1.2.1 r) (transferStepPair hd L 1).1.2.2.1 ((transferStepPair hd L 1).1.2.2.2 r) = e
            then ε else 0) :=
        Finset.sum_congr rfl fun r hr => by
          have hr0 : r ≠ rZero hd := (Finset.mem_erase.mp hr).1
          have hrl : r ≠ rLast hd := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [transferStepPair, swapOrdList, pairLastVec, hr0, hrl]
      rw [hcancelR]
      simp [transferStepPair, swapOrdList, pairLastVec]
    · have hne0 : j.1 ≠ 0 := by omega
      have hne2m : j.1 ≠ 2 * m := by omega
      have hfwd_eq : fwdSlots hd j = {rLast hd} := by simp [fwdSlots, hne0, hne2m]
      have hgt1 : ¬ (j.1 + 1 < j₀.1) := by omega
      have hne1 : j.1 + 1 ≠ j₀.1 := by omega
      unfold fwdSlotMass bwdSlotMass transferDelta
      simp only [hlt, heq, hgt1, hne1, ↓reduceIte]
      rw [hdiff_sum, hdiff_sum, hfwd_eq, Finset.sum_singleton, Finset.sum_singleton, hbwd_eq]
      rw [← Finset.add_sum_erase _ _ h0in_bwd, ← Finset.add_sum_erase _ _ h0in_bwd]
      let k := j.1 - j₀.1
      have hk_next : j.1 + 1 - j₀.1 = k + 1 := by simp [k]; omega
      change _ = _ - _
      rw [show j.1 - j₀.1 = k from rfl, hk_next]
      have hcancelR : ∑ r ∈ (Finset.univ.erase (rLast hd)).erase (rZero hd),
          (if (transferStepPair hd L (k + 1)).2.1.1 r = c ∧
            mkE ((transferStepPair hd L (k + 1)).2.2.1 r) (transferStepPair hd L (k + 1)).2.2.2.1
              ((transferStepPair hd L (k + 1)).2.2.2.2 r) = e then ε else 0) =
          ∑ r ∈ (Finset.univ.erase (rLast hd)).erase (rZero hd),
          (if (transferStepPair hd L (k + 1)).1.1.1 r = c ∧
            mkE ((transferStepPair hd L (k + 1)).1.2.1 r) (transferStepPair hd L (k + 1)).1.2.2.1
              ((transferStepPair hd L (k + 1)).1.2.2.2 r) = e then ε else 0) :=
        Finset.sum_congr rfl fun r hr => by
          have hr0 : r ≠ rZero hd := (Finset.mem_erase.mp hr).1
          have hrl : r ≠ rLast hd := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          by_cases hodd : (k + 1) % 2 = 1
          · simp [transferStepPair, hodd, swapOrdList, pairLastVec, hr0, hrl]
          · simp [transferStepPair, hodd, pairLastVec, hr0, hrl]
      rw [hcancelR]
      by_cases hkodd : k % 2 = 1
      · have hkeven : (k + 1) % 2 ≠ 1 := by omega
        simp [transferStepPair, hkodd, hkeven, swapOrdList, pairLastVec, Ne.symm hne0l]
      · have hk1odd : (k + 1) % 2 = 1 := by omega
        simp [transferStepPair, hkodd, hk1odd, swapOrdList, pairLastVec, Ne.symm hne0l, visBoxSub_visBoxSub]


end Charges
end Paper3
