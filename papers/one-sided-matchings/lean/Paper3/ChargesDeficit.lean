import Paper3.ChargesTransfer

/-!
# Paper 3, §6.1: Uniform full-list weights plus deficit transfers (`fullPlusDeficitWeight`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-- Uniform distribution on all full ordered lists at each level `j` with total `levelMass d m j` (§6.1). -/
def unifFullWeight {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type} [Fintype Block]
    (j : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) : ℚ :=
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  if isFullList L then levelMass d m j / (Fulls.card : ℚ) else 0

theorem fullLists_nonempty {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    [Fintype Block] [Nonempty Block] :
    (Finset.univ.filter (isFullList (d := d) (a0 := a0) (a1 := a1) (g := g) (Block := Block))).Nonempty := by
  let C : {C : Fin d → Fin (d + 1) // Function.Injective C} :=
    ⟨fun r => ⟨r.1, by omega⟩, fun x y h => Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
  let b₀ : Block := Classical.arbitrary Block
  let L : OrdList d a0 a1 g Block := (C, pairLastVec hd (visBoxZero _), b₀, Equiv.refl _)
  exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_pairLastVec hd _⟩⟩

/-- Slot-permutation symmetry of `unifFullWeight`: every slot `r : Fin d` has the EXACT SAME
marginal mass on `(c, e)`! -/
theorem unifFullWeight_slot_symm {d m p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block E : Type} [Fintype Block]
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (j : Fin (2 * m + 1)) (r₁ r₂ : Fin d) (c : Fin (d + 1)) (e : E) :
    (∑ L : OrdList d a0 a1 g Block,
      if L.1.1 r₁ = c ∧ mkE (L.2.1 r₁) L.2.2.1 (L.2.2.2 r₁) = e then unifFullWeight j L else 0) =
    (∑ L : OrdList d a0 a1 g Block,
      if L.1.1 r₂ = c ∧ mkE (L.2.1 r₂) L.2.2.1 (L.2.2.2 r₂) = e then unifFullWeight j L else 0) := by
  let τ : Equiv.Perm (Fin d) := Equiv.swap r₁ r₂
  let φ : OrdList d a0 a1 g Block → OrdList d a0 a1 g Block :=
    fun L => (⟨L.1.1 ∘ τ, L.1.2.comp τ.injective⟩, L.2.1 ∘ τ, L.2.2.1, τ.trans L.2.2.2)
  have hφ_invol : ∀ L, φ (φ L) = L := fun L => by
    rcases L with ⟨⟨C, hC⟩, V, b, π⟩
    refine Prod.ext (Subtype.ext (funext fun r => by simp [φ, τ]))
      (Prod.ext (funext fun r => by simp [φ, τ]) (Prod.ext rfl (Equiv.ext fun r => by simp [φ, τ])))
  have hφ_full : ∀ L, isFullList (φ L) ↔ isFullList L := fun L => by
    unfold isFullList
    have hsum : (∑ r : Fin d, visBoxVal ((φ L).2.1 r)) = ∑ r : Fin d, visBoxVal (L.2.1 r) :=
      Equiv.sum_comp τ (fun r => visBoxVal (L.2.1 r))
    rw [hsum]
  refine Finset.sum_bij (fun L _ => φ L) (fun _ _ => Finset.mem_univ _)
    (fun L₁ _ L₂ _ h => by have := congrArg φ h; rwa [hφ_invol, hφ_invol] at this)
    (fun L _ => ⟨φ L, Finset.mem_univ _, hφ_invol L⟩) (fun L _ => ?_)
  have hw : unifFullWeight j (φ L) = unifFullWeight j L := by
    unfold unifFullWeight; simp only [hφ_full]
  simp [φ, τ, hw]

theorem unifFullWeight_balanced {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block E : Type} [Fintype Block]
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E)
    (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : E) :
    fwdSlotMass hd mkE unifFullWeight j c e =
    bwdSlotMass hd mkE unifFullWeight ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e := by
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  let countAt (r : Fin d) : ℚ :=
    ∑ L : OrdList d a0 a1 g Block,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then
        (if isFullList L then (1 : ℚ) / (Fulls.card : ℚ) else 0) else 0
  have hscale : ∀ (j' : Fin (2 * m + 1)) (r : Fin d),
      (∑ L : OrdList d a0 a1 g Block,
        if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then unifFullWeight j' L else 0) =
      levelMass d m j' * countAt r := fun j' r => by
    unfold countAt unifFullWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    split_ifs <;> ring
  have hcnt_const : ∀ r : Fin d, countAt r = countAt (rZero hd) := fun r => by
    have h := unifFullWeight_slot_symm (m := m) mkE ⟨0, by omega⟩ r (rZero hd) c e
    rw [hscale, hscale] at h
    exact mul_left_cancel₀ (levelMass_pos hd ⟨0, by omega⟩).ne' h
  unfold fwdSlotMass bwdSlotMass
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  have hL : (∑ r ∈ fwdSlots hd j, ∑ L : OrdList d a0 a1 g Block,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then unifFullWeight j L else 0) =
      ((fwdSlots hd j).card : ℚ) * levelMass d m j * countAt (rZero hd) := by
    simp_rw [hscale, hcnt_const, Finset.sum_const, nsmul_eq_mul]; ring
  let j1 : Fin (2 * m + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
  have hR : (∑ r ∈ bwdSlots hd j1, ∑ L : OrdList d a0 a1 g Block,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then unifFullWeight j1 L else 0) =
      ((bwdSlots hd j1).card : ℚ) * levelMass d m j1 * countAt (rZero hd) := by
    simp_rw [hscale, hcnt_const, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hL, hR]
  congr 1
  have hbwd_card : (bwdSlots hd j1).card = d - 1 := by simp [bwdSlots, j1]
  rw [hbwd_card]
  have hne2m : j.1 ≠ 2 * m := by omega
  by_cases h0 : j.1 = 0
  · have hfwd_card : (fwdSlots hd j).card = d := by simp [fwdSlots, h0]
    rw [hfwd_card]
    unfold levelMass
    simp only [j1, h0, ↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega]
    have hpow : (2 * m : ℕ) = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [hpow, pow_succ]
    ring
  · have hfwd_card : (fwdSlots hd j).card = 1 := by simp [fwdSlots, h0, hne2m]
    rw [hfwd_card]
    unfold levelMass
    simp only [j1, h0, ↓reduceIte, show j.1 + 1 ≠ 0 by omega]
    have hpow : 2 * m - j.1 = (2 * m - (j.1 + 1)) + 1 := by omega
    rw [hpow, pow_succ]
    ring

/-- §6.1. The uniform law on full lists starts with total mass Nⱼ. -/
theorem unifFullWeight_total {d m p0 p1 pg : ℕ} (hd : 3 ≤ d)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (j : Fin (2 * m + 1)) :
    ∑ L : OrdList d a0 a1 g Block, unifFullWeight j L = levelMass d m j := by
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  have hJ : (0 : ℚ) < (Fulls.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr (fullLists_nonempty hd)
  change (∑ L : OrdList d a0 a1 g Block,
    if isFullList L then levelMass d m j / (Fulls.card : ℚ) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (Fulls.card : ℚ) * (levelMass d m j / (Fulls.card : ℚ)) = _
  field_simp

/-- §6.1. At each level the credit of one transfer cancels its debit. -/
theorem transferDelta_total {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} {Block : Type} [Fintype Block]
    (ε : ℚ) (j₀ : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block)
    (j : Fin (2 * m + 1)) :
    ∑ M : OrdList d a0 a1 g Block, transferDelta hd ε j₀ L j M = 0 := by
  unfold transferDelta
  by_cases h : j.1 < j₀.1
  · simp [h]
  have mass (A : OrdList d a0 a1 g Block) : (∑ M, if M = A then ε else 0) = ε := by
    rw [Finset.sum_eq_single A]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  by_cases h' : j.1 = j₀.1 <;> simp [h, h', Finset.sum_sub_distrib, mass]

/-- §6.1. At a fixed level, S can be any collection of chains that have already
transferred mass there. Every such intermediate stage has the original total Nⱼ. -/
theorem transferStage_total {d m p0 p1 pg : ℕ} (hd : 3 ≤ d)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (ε : ℚ)
    (S : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block)) (j : Fin (2 * m + 1)) :
    (∑ L : OrdList d a0 a1 g Block,
      (unifFullWeight j L + ∑ p ∈ S, transferDelta hd ε p.1 p.2 j L)) = levelMass d m j := by
  rw [Finset.sum_add_distrib, unifFullWeight_total hd, Finset.sum_comm]
  simp only [transferDelta_total, Finset.sum_const_zero, add_zero]

/-- §6.1. Even if all H chains withdraw from the same full list, its mass at every
stage is at least Nⱼ/J − Hε ≥ ε > 0. The step ε uses all H chains throughout. -/
theorem transferStage_bound {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (i : Bool)
    (j : Fin (2 * m + 1)) {L : OrdList d a0 a1 g Block} (hL : isFullList L) :
    let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
    let DefPairs : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block) :=
      Finset.univ.filter fun p => isDeficientPair i p.1 p.2
    let ε : ℚ := 1 / (((DefPairs.card : ℚ) + 1) * (Fulls.card : ℚ))
    ∀ S ⊆ DefPairs, 0 < ε ∧
      ε ≤ levelMass d m j / (Fulls.card : ℚ) - (DefPairs.card : ℚ) * ε ∧
      levelMass d m j / (Fulls.card : ℚ) - (DefPairs.card : ℚ) * ε ≤
        unifFullWeight j L + ∑ p ∈ S, transferDelta hd ε p.1 p.2 j L := by
  intro Fulls DefPairs ε S hS
  have hJpos : (0 : ℚ) < (Fulls.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr (fullLists_nonempty hd)
  have hHpos : (0 : ℚ) < (DefPairs.card : ℚ) + 1 := by positivity
  have hεpos : 0 < ε := by positivity
  have hterm : ∀ p ∈ S, -ε ≤ transferDelta hd ε p.1 p.2 j L := fun p _ => by
    unfold transferDelta; dsimp only
    split_ifs <;> linarith
  have hsum : -((S.card : ℚ) * ε) ≤ ∑ p ∈ S, transferDelta hd ε p.1 p.2 j L := by
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hunif : (1 : ℚ) / (Fulls.card : ℚ) ≤ levelMass d m j / (Fulls.card : ℚ) :=
    div_le_div_of_nonneg_right (levelMass_ge_one hd j) hJpos.le
  have hcalc : (1 : ℚ) / (Fulls.card : ℚ) - (DefPairs.card : ℚ) * ε = ε := by
    dsimp only [ε]; field_simp [hJpos.ne', hHpos.ne']; ring
  have hc : (S.card : ℚ) ≤ (DefPairs.card : ℚ) := by exact_mod_cast Finset.card_le_card hS
  refine ⟨hεpos, by linarith only [hunif, hcalc], ?_⟩
  have hw : unifFullWeight j L = levelMass d m j / (Fulls.card : ℚ) := by
    unfold unifFullWeight
    exact ite_eq_left hL
  rw [hw, sub_eq_add_neg]
  exact add_le_add le_rfl ((neg_le_neg (mul_le_mul_of_nonneg_right hc hεpos.le)).trans hsum)

/-- Combined §6.1 ordered-list weight: uniform full-list law + all deficient-list transfer chains
with step size `ε = 1 / ((H + 1) * J)`. -/
def fullPlusDeficitWeight {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {Block : Type}
    [Fintype Block] (i : Bool) (j : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) : ℚ :=
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  let DefPairs : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block) :=
    Finset.univ.filter fun p => isDeficientPair i p.1 p.2
  let ε : ℚ := 1 / (((DefPairs.card : ℚ) + 1) * (Fulls.card : ℚ))
  unifFullWeight j L + ∑ p ∈ DefPairs, transferDelta hd ε p.1 p.2 j L

/-- §6.1. After all transfers the total at level j is still Nⱼ. -/
theorem fullPlusDeficitWeight_total {d m p0 p1 pg : ℕ} (hd : 3 ≤ d)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (i : Bool) (j : Fin (2 * m + 1)) :
    ∑ L : OrdList d a0 a1 g Block, fullPlusDeficitWeight hd i j L = levelMass d m j := by
  unfold fullPlusDeficitWeight
  exact transferStage_total hd _ _ j

/-- §6.1. A full list retains positive mass when all chains have acted. -/
theorem fullPlusDeficitWeight_pos_of_full {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (i : Bool)
    (j : Fin (2 * m + 1)) {L : OrdList d a0 a1 g Block} (hL : isFullList L) :
    0 < fullPlusDeficitWeight hd i j L := by
  obtain ⟨hε, hmin, hrem⟩ := transferStage_bound hd i j hL _ (Finset.Subset.refl _)
  exact hε.trans_le (hmin.trans hrem)

theorem fullPlusDeficitWeight_pos_of_deficient {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (i : Bool)
    {j : Fin (2 * m + 1)} {L : OrdList d a0 a1 g Block} (hdef : isDeficientPair i j L) :
    0 < fullPlusDeficitWeight hd i j L := by
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  let DefPairs : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block) :=
    Finset.univ.filter fun p => isDeficientPair i p.1 p.2
  let ε : ℚ := 1 / (((DefPairs.card : ℚ) + 1) * (Fulls.card : ℚ))
  have hJpos : (0 : ℚ) < (Fulls.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr (fullLists_nonempty hd)
  have hεpos : 0 < ε := by positivity
  have hunif0 : unifFullWeight j L = 0 := by
    unfold unifFullWeight; exact ite_eq_right hdef.2.2
  have hp_mem : (j, L) ∈ DefPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef⟩
  have hsum : (∑ p ∈ DefPairs, transferDelta hd ε p.1 p.2 j L) = ε := by
    rw [Finset.sum_eq_single (j, L)]
    · unfold transferDelta
      have hne : L ≠ fixDeficitList hd L := fun h =>
        hdef.2.2 (h ▸ isFullList_fixDeficitList hd hdef.2.1)
      simp [hne]
    · intro p hp hne
      have hpdef : isDeficientPair i p.1 p.2 := (Finset.mem_filter.mp hp).2
      unfold transferDelta
      by_cases h1 : j.1 < p.1.1
      · simp [h1]
      · by_cases h2 : j.1 = p.1.1
        · have hneL : L ≠ p.2 := fun h => hne (Prod.ext (Fin.ext h2.symm) h.symm)
          have hneF : L ≠ fixDeficitList hd p.2 := fun h =>
            hdef.2.2 (h ▸ isFullList_fixDeficitList hd hpdef.2.1)
          simp [h2, hneL, hneF]
        · have hfull := isFullList_transferStepPair hd p.2 (j.1 - p.1.1)
          have hne1 : L ≠ (transferStepPair hd p.2 (j.1 - p.1.1)).1 := fun h => hdef.2.2 (h ▸ hfull.1)
          have hne2 : L ≠ (transferStepPair hd p.2 (j.1 - p.1.1)).2 := fun h => hdef.2.2 (h ▸ hfull.2)
          simp [h1, h2, hne1, hne2]
    · intro hnot; exact (hnot hp_mem).elim
  change 0 < unifFullWeight j L + ∑ p ∈ DefPairs, transferDelta hd ε p.1 p.2 j L
  rw [hunif0, hsum, zero_add]; exact hεpos

theorem fullPlusDeficitWeight_eq_zero_of_other {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] (i : Bool)
    {j : Fin (2 * m + 1)} {L : OrdList d a0 a1 g Block}
    (hnfull : ¬ isFullList L) (hndef : ¬ isDeficientPair i j L) :
    fullPlusDeficitWeight hd i j L = 0 := by
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  let DefPairs : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block) :=
    Finset.univ.filter fun p => isDeficientPair i p.1 p.2
  let ε : ℚ := 1 / (((DefPairs.card : ℚ) + 1) * (Fulls.card : ℚ))
  have hunif0 : unifFullWeight j L = 0 := by unfold unifFullWeight; exact ite_eq_right hnfull
  have hsum0 : (∑ p ∈ DefPairs, transferDelta hd ε p.1 p.2 j L) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpdef : isDeficientPair i p.1 p.2 := (Finset.mem_filter.mp hp).2
    unfold transferDelta
    by_cases h1 : j.1 < p.1.1
    · simp [h1]
    · by_cases h2 : j.1 = p.1.1
      · have hneL : L ≠ p.2 := fun h => hndef (by rwa [show j = p.1 from Fin.ext h2, h])
        have hneF : L ≠ fixDeficitList hd p.2 := fun h =>
          hnfull (h ▸ isFullList_fixDeficitList hd hpdef.2.1)
        simp [h2, hneL, hneF]
      · have hfull := isFullList_transferStepPair hd p.2 (j.1 - p.1.1)
        have hne1 : L ≠ (transferStepPair hd p.2 (j.1 - p.1.1)).1 := fun h => hnfull (h ▸ hfull.1)
        have hne2 : L ≠ (transferStepPair hd p.2 (j.1 - p.1.1)).2 := fun h => hnfull (h ▸ hfull.2)
        simp [h1, h2, hne1, hne2]
  change unifFullWeight j L + ∑ p ∈ DefPairs, transferDelta hd ε p.1 p.2 j L = 0
  rw [hunif0, hsum0, add_zero]

theorem fullPlusDeficitWeight_nonneg {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block : Type} [Fintype Block] [Nonempty Block] (i : Bool)
    (j : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Block) :
    0 ≤ fullPlusDeficitWeight hd i j L := by
  by_cases hf : isFullList L
  · exact (fullPlusDeficitWeight_pos_of_full hd i j hf).le
  · by_cases hdef : isDeficientPair i j L
    · exact (fullPlusDeficitWeight_pos_of_deficient hd i hdef).le
    · rw [fullPlusDeficitWeight_eq_zero_of_other hd i hf hdef]

theorem fullPlusDeficitWeight_balanced {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {Block E : Type} [Fintype Block]
    (mkE : ThreeBox a0 a1 g → Block → Fin d → E) (i : Bool)
    (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : E) :
    fwdSlotMass hd mkE (fullPlusDeficitWeight hd i) j c e =
    bwdSlotMass hd mkE (fullPlusDeficitWeight hd i) ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e := by
  let Fulls : Finset (OrdList d a0 a1 g Block) := Finset.univ.filter isFullList
  let DefPairs : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block) :=
    Finset.univ.filter fun p => isDeficientPair i p.1 p.2
  let ε : ℚ := 1 / (((DefPairs.card : ℚ) + 1) * (Fulls.card : ℚ))
  have hite_split : ∀ (P : Prop) [Decidable P] (a : ℚ) (S : Finset (Fin (2 * m + 1) × OrdList d a0 a1 g Block))
      (f : (Fin (2 * m + 1) × OrdList d a0 a1 g Block) → ℚ),
      (if P then a + ∑ p ∈ S, f p else 0) =
      (if P then a else 0) + ∑ p ∈ S, if P then f p else 0 := fun P _ a S f => by
    by_cases hP : P <;> simp [hP]
  have hlin_fwd : fwdSlotMass hd mkE (fullPlusDeficitWeight hd i) j c e =
      fwdSlotMass hd mkE unifFullWeight j c e +
      ∑ p ∈ DefPairs, fwdSlotMass hd mkE (transferDelta hd ε p.1 p.2) j c e := by
    unfold fwdSlotMass fullPlusDeficitWeight
    dsimp only
    simp_rw [hite_split, Finset.sum_add_distrib]
    congr 1
    trans (∑ L : OrdList d a0 a1 g Block, ∑ p ∈ DefPairs, ∑ r ∈ fwdSlots hd j,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then transferDelta hd ε p.1 p.2 j L else 0)
    · exact Finset.sum_congr rfl fun L _ => Finset.sum_comm
    · exact Finset.sum_comm
  let j1 : Fin (2 * m + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
  have hlin_bwd : bwdSlotMass hd mkE (fullPlusDeficitWeight hd i) j1 c e =
      bwdSlotMass hd mkE unifFullWeight j1 c e +
      ∑ p ∈ DefPairs, bwdSlotMass hd mkE (transferDelta hd ε p.1 p.2) j1 c e := by
    unfold bwdSlotMass fullPlusDeficitWeight
    dsimp only
    simp_rw [hite_split, Finset.sum_add_distrib]
    congr 1
    trans (∑ L : OrdList d a0 a1 g Block, ∑ p ∈ DefPairs, ∑ r ∈ bwdSlots hd j1,
      if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then transferDelta hd ε p.1 p.2 j1 L else 0)
    · exact Finset.sum_congr rfl fun L _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hlin_fwd, hlin_bwd, unifFullWeight_balanced hd mkE j hj c e]
  congr 1
  exact Finset.sum_congr rfl fun p _ => transferDelta_balanced hd mkE ε p.1 p.2 j hj c e


end Charges
end Paper3
