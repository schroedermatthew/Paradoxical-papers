import Paper3.ChargesPosT
import Paper3.ChargesTerminal

/-!
# Paper 3, §6.3: Vector charge space `ChargeVec`, slot-balance total identity, and `initChargeT0`
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-! ### `GDecomp`, `ChargeVec`, `bVec`, `oneVec`, and initial charge on `T₀` (§6.3) -/

/-- Ordered `d`-tuples of `GBox g` vectors summing to `g` (family `ℱ` in §6.3). -/
abbrev GDecomp {d : ℕ} (g : Fin d → ℕ) :=
  {F : Fin d → GBox g // (∑ r : Fin d, visBoxVal (F r)) = g}

/-- Countable finite-dimensional `ℚ`-vector space `Γ = ℚ^ℱ` (§6.3). -/
abbrev ChargeVec {d : ℕ} (g : Fin d → ℕ) := GDecomp g → ℚ

/-- Occurrence-count vector `b_z(F) = #{r | F_r = z}` in `ChargeVec g` (§6.3). -/
def bVec {d : ℕ} {g : Fin d → ℕ} (z : GBox g) : ChargeVec g :=
  fun F => ((Finset.univ.filter fun r : Fin d => F.1 r = z).card : ℚ)

/-- All-ones vector `1` in `ChargeVec g` (§6.3). -/
def oneVec {d : ℕ} {g : Fin d → ℕ} : ChargeVec g := fun _ => 1

theorem sum_bVec {d : ℕ} (g : Fin d → ℕ) :
    (∑ z : GBox g, bVec z) = (d : ℚ) • oneVec := by
  funext F
  simp only [Finset.sum_apply, bVec, Pi.smul_apply, oneVec, smul_eq_mul, mul_one]
  norm_cast
  have h := Finset.card_eq_sum_card_fiberwise (f := F.1) (s := Finset.univ) (t := Finset.univ)
    (fun r _ => Finset.mem_univ (F.1 r))
  simpa using h.symm

/-- Combine a family of `ℚ`-valued clopen charges into a `(ι → ℚ)`-valued clopen charge. -/
def piCharge {X ι : Type*} [TopologicalSpace X] (f : ι → ClopenCharge X ℚ) :
    ClopenCharge X (ι → ℚ) where
  val := fun U i => (f i).val U
  empty := funext fun i => (f i).empty
  add_disjoint := fun U V h => funext fun i => (f i).add_disjoint U V h


/-- Even-level minus odd-level mass identity for `levelMass d m` (§6.3):
counting retained slots on both sides gives `d * Even - d = d * Odd` (since every retained edge
between level `j` and `j + 1` has equal forward and backward slot mass, and the terminal level
`2m` has `d - 1` retained slots of mass `N_{2m} = d`); dividing by `d` yields `Even - Odd = 1`. -/
theorem sum_levelMass_even_sub_odd {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0), levelMass d m j) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 ≠ 0), levelMass d m j) = 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : Finset.univ.filter (fun j : Fin 1 => j.1 % 2 = 0) = {0} := by decide
    have h1 : Finset.univ.filter (fun j : Fin 1 => j.1 % 2 ≠ 0) = ∅ := by decide
    rw [h0, h1]; simp [levelMass]
  let fwd (j : Fin (2 * m + 1)) : ℚ :=
    if j.1 = 0 then (d : ℚ) * levelMass d m j
    else if j.1 = 2 * m then 0
    else levelMass d m j
  let bwd (j : Fin (2 * m + 1)) : ℚ :=
    if j.1 = 0 then 0 else ((d - 1 : ℕ) : ℚ) * levelMass d m j
  have hbal : ∀ (k : ℕ) (hk : k < 2 * m),
      fwd ⟨k, by omega⟩ = bwd ⟨k + 1, by omega⟩ := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0
      have hexp0 : 2 * m = (2 * m - 1) + 1 := by omega
      simp only [fwd, bwd, levelMass, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      conv_lhs => rw [hexp0]
      rw [pow_succ]; ring
    · have hexp : 2 * m - k = (2 * m - (k + 1)) + 1 := by omega
      simp only [fwd, bwd, levelMass, hk0, show k ≠ 2 * m by omega, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, hexp, pow_succ]
      ring
  have hret : ∀ j : Fin (2 * m + 1),
      fwd j + bwd j = (d : ℚ) * levelMass d m j - if j.1 = 2 * m then (d : ℚ) else 0 := fun j => by
    have hd_sub : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by norm_cast; omega
    have h2m0 : 2 * m ≠ 0 := by omega
    by_cases h0 : j.1 = 0
    · simp only [fwd, bwd, h0, show (0 : ℕ) ≠ 2 * m by omega, ↓reduceIte, add_zero, sub_zero]
    · by_cases htm : j.1 = 2 * m
      · have hNtm : levelMass d m j = (d : ℚ) := by
          unfold levelMass
          simp [htm, h2m0]
        simp only [fwd, bwd, htm, h2m0, ↓reduceIte, zero_add, hNtm]
        rw [← hd_sub]; ring
      · simp only [fwd, bwd, h0, htm, ↓reduceIte, sub_zero]
        rw [← hd_sub]; ring
  have hslot_eq :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0), (fwd j + bwd j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 ≠ 0), (fwd j + bwd j)) := by
    have hsum_even_fwd :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0), fwd j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 ≠ 0), bwd j) := by
      have htm_mem : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) ∈
          Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0) := by simp
      rw [← Finset.add_sum_erase _ _ htm_mem,
        show fwd ⟨2 * m, by omega⟩ = 0 by simp [fwd, show 2 * m ≠ 0 by omega], zero_add]
      refine Finset.sum_bij (fun j hj => ⟨j.1 + 1, by
          have hne : j.1 ≠ 2 * m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have := j.2; omega⟩)
        (fun j hj => by simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1 - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          have := j.2; omega)
        (fun j hj => by
          have hne : j.1 ≠ 2 * m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have := j.2
          exact hbal j.1 (by omega))
    have hsum_odd_fwd :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 ≠ 0), fwd j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0), bwd j) := by
      have h0_mem : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∈
          Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0) := by simp
      rw [← Finset.add_sum_erase _ _ h0_mem, show bwd ⟨0, by omega⟩ = 0 by simp [bwd], zero_add]
      refine Finset.sum_bij (fun j hj => ⟨j.1 + 1, by
          have := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩)
        (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at hj ⊢
          omega)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun j hj => by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at hj
          refine ⟨⟨j.1 - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun j hj => by
          have hodd := (Finset.mem_filter.mp hj).2
          have := j.2
          exact hbal j.1 (by omega))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_even_fwd, hsum_odd_fwd, add_comm]
  simp_rw [hret, Finset.sum_sub_distrib, ← Finset.mul_sum] at hslot_eq
  have htm_even : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0),
      if j.1 = 2 * m then (d : ℚ) else 0) = (d : ℚ) := by
    have hEq : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0),
        if j.1 = 2 * m then (d : ℚ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0),
          if j = ⟨2 * m, by omega⟩ then (d : ℚ) else 0 :=
      Finset.sum_congr rfl fun j _ => by simp [Fin.ext_iff]
    rw [hEq, Finset.sum_ite_eq']
    simp
  have htm_odd : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 ≠ 0),
      if j.1 = 2 * m then (d : ℚ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hodd := (Finset.mem_filter.mp hj).2
    simp [show j.1 ≠ 2 * m by omega]
  rw [htm_even, htm_odd, sub_zero] at hslot_eq
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hd_ne
  linarith

private def initC0 (d : ℕ) : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩

private theorem initC0_injective (d : ℕ) : Function.Injective (initC0 d) :=
  fun _ _ h => Fin.ext (by simpa [initC0] using Fin.ext_iff.mp h)

private def initV0 {d : ℕ} {a0 a1 g : Fin d → ℕ} (F : GDecomp g) : Fin d → ThreeBox a0 a1 g :=
  fun r =>
    mkVisBox (fun b => match b with
      | Sum.inl q => if r.1 = 0 then a0 q else 0
      | Sum.inr (Sum.inl q) => if r.1 = 0 then a1 q else 0
      | Sum.inr (Sum.inr q) => visBoxVal (F.1 r) q) (fun b => by
        rcases b with q | (q | q)
        · split_ifs <;> simp [ThreeTotal, visTotal]
        · split_ifs <;> simp [ThreeTotal, visTotal]
        · simpa [ThreeTotal, visTotal] using visBoxVal_le (F.1 r) q)

/-- Single-list permutation `BalancedStars` on `T₀` for one coordinate `F : GDecomp g` (§6.3). -/
def initBalancedStarsT0 {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (F : GDecomp g) :
    BalancedStars (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec := by
  let spec := (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec
  let mkE : ThreeBox a0 a1 g → Unit → Fin d → ThreeBox a0 a1 g := fun v _ _ => v
  have hV0_full : (∑ r : Fin d, visBoxVal (initV0 (a0 := a0) (a1 := a1) F r)) = ThreeTotal a0 a1 g := by
    funext b; simp only [Finset.sum_apply]
    rcases b with q | (q | q)
    · rw [Finset.sum_eq_single (rZero hd)]
      · simp only [initV0, rZero, ThreeTotal, visTotal]; rfl
      · intro r _ hr; have : r.1 ≠ 0 := fun h => hr (Fin.ext h); simp [initV0, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (rZero hd)]
      · simp only [initV0, rZero, ThreeTotal, visTotal]; rfl
      · intro r _ hr; have : r.1 ≠ 0 := fun h => hr (Fin.ext h); simp [initV0, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hF := congrFun F.2 q
      simpa [initV0, ThreeTotal, visTotal, Finset.sum_apply] using hF
  let permList (σ : Equiv.Perm (Fin d)) : OrdList d a0 a1 g Unit :=
    (⟨initC0 d ∘ σ, (initC0_injective d).comp σ.injective⟩, initV0 (a0 := a0) (a1 := a1) F ∘ σ, (), Equiv.refl _)
  have hperm_inj : Function.Injective permList := fun σ₁ σ₂ h => by
    have hc : initC0 d ∘ σ₁ = initC0 d ∘ σ₂ := congrArg (fun L : OrdList d a0 a1 g Unit => L.1.1) h
    exact Equiv.ext fun r => initC0_injective d (congrFun hc r)
  have hperm_full : ∀ σ, isFullList (permList σ) := fun σ => by
    unfold isFullList
    change (∑ r : Fin d, visBoxVal (initV0 (a0 := a0) (a1 := a1) F (σ r))) = ThreeTotal a0 a1 g
    rw [Equiv.sum_comp σ (fun r => visBoxVal (initV0 (a0 := a0) (a1 := a1) F r))]
    exact hV0_full
  let w : Fin (2 * m + 1) → OrdList d a0 a1 g Unit → ℚ := fun j L =>
    if ∃ σ : Equiv.Perm (Fin d), L = permList σ then levelMass d m j / (Nat.factorial d : ℚ) else 0
  have hfac_pos : (0 : ℚ) < (Nat.factorial d : ℚ) := by exact_mod_cast Nat.factorial_pos d
  have hnonneg : ∀ j L, 0 ≤ w j L := fun j L => by
    unfold w; split_ifs
    · exact div_nonneg (levelMass_pos hd j).le hfac_pos.le
    · exact le_rfl
  have hpos_ex : ∃ j L, 0 < w j L :=
    ⟨⟨0, by omega⟩, permList 1, by simp [w]; exact div_pos (levelMass_pos hd _) hfac_pos⟩
  have hallow : ∀ j L, 0 < w j L → ordStar hd hm mkE j L ∈ spec.allowedStar := fun j L hpos => by
    have hex : ∃ σ, L = permList σ := by by_contra h; simp [w, h] at hpos
    rcases hex with ⟨σ, rfl⟩
    exact ordStar_mem_visTreeSpec hd hm j (Or.inl (hperm_full σ))
  -- Slot balance via permutation symmetry (`σ ↦ σ * Equiv.swap r₁ r₂`)!
  have hbal : ∀ (j : Fin (2 * m + 1)) (hj : j.1 < 2 * m) (c : Fin (d + 1)) (e : ThreeBox a0 a1 g),
      fwdSlotMass hd mkE w j c e = bwdSlotMass hd mkE w ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c e := by
    intro j hj c e
    let cnt (r : Fin d) : ℚ :=
      ∑ σ : Equiv.Perm (Fin d),
        if initC0 d (σ r) = c ∧ initV0 (a0 := a0) (a1 := a1) F (σ r) = e then
          (1 : ℚ) / (Nat.factorial d : ℚ) else 0
    have hcnt_symm : ∀ r : Fin d, cnt r = cnt (rZero hd) := fun r => by
      let τ : Equiv.Perm (Fin d) := Equiv.swap r (rZero hd)
      refine Finset.sum_bij (fun σ _ => τ.trans σ)
        (fun _ _ => Finset.mem_univ _)
        (fun σ₁ _ σ₂ _ h => Equiv.ext fun x => by
          have := Equiv.congr_fun h (τ x); simp [τ] at this; exact this)
        (fun σ _ => ⟨τ.trans σ, Finset.mem_univ _, Equiv.ext fun x => by simp [τ]⟩)
        (fun σ _ => by simp [τ])
    have hslot_eval : ∀ (j' : Fin (2 * m + 1)) (r : Fin d),
        (∑ L : OrdList d a0 a1 g Unit,
          if L.1.1 r = c ∧ mkE (L.2.1 r) L.2.2.1 (L.2.2.2 r) = e then w j' L else 0) =
        levelMass d m j' * cnt r := fun j' r => by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image permList))]
      · rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => hperm_inj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hex : ∃ σ', permList σ = permList σ' := ⟨σ, rfl⟩
        simp only [w, hex, ↓reduceIte, permList, mkE, Function.comp_apply]
        split_ifs <;> ring
      · intro L _ hL
        have hno : ¬ ∃ σ, L = permList σ := fun ⟨σ, hσ⟩ =>
          hL (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ.symm⟩)
        simp [w, hno]
    have hL : fwdSlotMass hd mkE w j c e =
        ((fwdSlots hd j).card : ℚ) * (levelMass d m j * cnt (rZero hd)) := by
      unfold fwdSlotMass
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun r _ =>
        (Finset.sum_congr rfl fun L _ => by split_ifs <;> rfl).trans
          ((hslot_eval j r).trans (by rw [hcnt_symm r]))).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    let j1 : Fin (2 * m + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
    have hR : bwdSlotMass hd mkE w j1 c e =
        ((bwdSlots hd j1).card : ℚ) * (levelMass d m j1 * cnt (rZero hd)) := by
      unfold bwdSlotMass
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun r _ =>
        (Finset.sum_congr rfl fun L _ => by split_ifs <;> rfl).trans
          ((hslot_eval j1 r).trans (by rw [hcnt_symm r]))).trans ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    change fwdSlotMass hd mkE w j c e = bwdSlotMass hd mkE w j1 c e
    rw [hL, hR]
    have hbwd_card : (bwdSlots hd j1).card = d - 1 := by simp [bwdSlots, j1]
    rw [hbwd_card]
    have hne2m : j.1 ≠ 2 * m := by omega
    by_cases h0 : j.1 = 0
    · have hfwd_card : (fwdSlots hd j).card = d := by simp [fwdSlots, h0]
      rw [hfwd_card]; unfold levelMass; dsimp only [j1]
      simp only [h0, ↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega]
      have hpow : (2 * m : ℕ) = (2 * m - 1) + 1 := by omega
      conv_lhs => rw [hpow, pow_succ]
      ring
    · have hfwd_card : (fwdSlots hd j).card = 1 := by simp [fwdSlots, h0, hne2m]
      rw [hfwd_card]; unfold levelMass; dsimp only [j1]
      simp only [h0, ↓reduceIte, show j.1 + 1 ≠ 0 by omega]
      have hpow : 2 * m - j.1 = (2 * m - (j.1 + 1)) + 1 := by omega
      rw [hpow, pow_succ]
      ring
  exact ordListToBalancedStars hd hm spec.side spec.allowedStar spec.isClosed_allowedStar
    spec.nonempty_allowedStar spec.star_bipartite spec.star_deg spec.star_extend
    mkE w hnonneg hpos_ex hallow hbal

/-- Helper: evaluate root-star sum of `initBalancedStarsT0` as a direct sum over `(j, σ)`. -/
theorem initBalancedStarsT0_rootStar_sum {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (F : GDecomp g)
    (Q : (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.StarData → Prop)
    (hQ : IsClopen {x : FullTree (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec |
      Q ((partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.bareStarAt x.1.1 RWord.nil)}) :
    (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge.val ⟨_, hQ⟩ =
    ∑ j : Fin (2 * m + 1), ∑ σ : Equiv.Perm (Fin d),
      if Q (mkLevelVisStar hm j (initC0 d ∘ σ) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd)) then
        levelMass d m j / (Nat.factorial d : ℚ) else 0 := by
  unfold initBalancedStarsT0
  rw [ordListToBalancedStars_rootStar]
  let permList (σ : Equiv.Perm (Fin d)) : OrdList d a0 a1 g Unit :=
    (⟨initC0 d ∘ σ, (initC0_injective d).comp σ.injective⟩, initV0 (a0 := a0) (a1 := a1) F ∘ σ, (), Equiv.refl _)
  have hperm_inj : Function.Injective permList := fun σ₁ σ₂ h => by
    have hc : initC0 d ∘ σ₁ = initC0 d ∘ σ₂ := congrArg (fun L : OrdList d a0 a1 g Unit => L.1.1) h
    exact Equiv.ext fun r => initC0_injective d (congrFun hc r)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image permList))]
  · rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => hperm_inj h)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hex : ∃ σ' : Equiv.Perm (Fin d), permList σ = permList σ' := ⟨σ, rfl⟩
    dsimp only [permList] at hex ⊢
    simp only [hex, ↓reduceIte, ordStar_vis_eq_mkLevelVisStar]
  · intro L _ hL
    have hno : ¬ ∃ σ : Equiv.Perm (Fin d), L = permList σ := fun ⟨σ, hσ⟩ =>
      hL (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ.symm⟩)
    dsimp only [permList] at hno
    simp [hno]

/-- **§6.3 Initial vector-valued charge `initChargeT0` on `T₀`**:
old-edge invariant, assigns `bVec z` to `termCellT (cStar d) z`, `0` to every other terminal cell,
and satisfies `side 0 - side 1 = oneVec`. -/
def initChargeT0 {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m) (a0 a1 g : Fin d → ℕ) :
    ClopenCharge (FullTree (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec) (ChargeVec g) :=
  piCharge fun F => (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge

theorem initChargeT0_invariant {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m) (a0 a1 g : Fin d → ℕ)
    (c : Fin (d + 1)) :
    (initChargeT0 hd hm a0 a1 g).Preserves (initChargeT0 hd hm a0 a1 g)
      ((partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.fullTurn c) :=
  fun U => funext fun F => (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge_invariant c U

theorem initChargeT0_termCell {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (c : Fin (d + 1)) (z : GBox g) :
    (initChargeT0 hd hm a0 a1 g).val ⟨termCellT hd hm a0 a1 g false c z,
      isClopen_termCellT hd hm a0 a1 g false c z⟩ =
    if c = cStar d then bVec z else 0 := by
  funext F
  change (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge.val
    ⟨{x | ((partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.bareStarAt x.1.1 RWord.nil).1.1 = 2 * m ∧
      termColor d hd ((partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.bareStarAt x.1.1 RWord.nil) = c ∧
      termDeficit ((partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.bareStarAt x.1.1 RWord.nil) = z},
      isClopen_termCellT hd hm a0 a1 g false c z⟩ = _
  rw [initBalancedStarsT0_rootStar_sum hd hm a0 a1 g F
    (fun st => st.1.1 = 2 * m ∧ termColor d hd st = c ∧ termDeficit st = z)
    (isClopen_termCellT hd hm a0 a1 g false c z)]
  -- Only `j = 2 * m` survives!
  rw [Finset.sum_eq_single (⟨2 * m, by omega⟩ : Fin (2 * m + 1))]
  · -- At `j = 2 * m`: `cStar d` is ALWAYS missing, so `termColor = cStar d`, and `termDeficit = F.1 (σ (rLast hd))`!
    have htc_cstar : ∀ σ : Equiv.Perm (Fin d),
        termColor d hd (mkLevelVisStar hm ⟨2 * m, by omega⟩ (initC0 d ∘ σ) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd)) = cStar d := by
      intro σ
      have hmiss : cStar d ∈ missingColors (mkLevelVisStar hm ⟨2 * m, by omega⟩ (initC0 d ∘ σ) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd)) := by
        simp only [missingColors, Finset.mem_filter, Finset.mem_univ, true_and]
        have hno : ∀ r, (initC0 d ∘ σ) r ≠ cStar d := fun r hr => by
          have := Fin.ext_iff.mp hr; simp only [initC0, cStar, Function.comp_apply] at this
          have := (σ r).2; omega
        rw [mkLevelVisStar_apply_not_mem hm ⟨2 * m, by omega⟩ (initC0 d ∘ σ) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd) hno]; rfl
      simp [termColor, hmiss]
    have htd_eq : ∀ σ : Equiv.Perm (Fin d),
        termDeficit (mkLevelVisStar hm ⟨2 * m, by omega⟩ (initC0 d ∘ σ) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd)) = F.1 (σ (rLast hd)) := by
      intro σ
      apply visBox_ext; funext q
      simp only [termDeficit, visBoxVal]
      rw [starVisSum_mkLevelVisStar_term hm rfl ((initC0_injective d).comp σ.injective) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd) (Sum.inr (Sum.inr q))]
      have hsum_all : (∑ r : Fin d, visBoxVal (F.1 (σ r)) q) = g q := by
        have h1 := Equiv.sum_comp σ (fun r => visBoxVal (F.1 r) q)
        have h2 : (∑ r : Fin d, visBoxVal (F.1 r) q) = g q := by
          simpa [Finset.sum_apply] using congrFun F.2 q
        exact h1.trans h2
      have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin d => visBoxVal (F.1 (σ r)) q)
        (Finset.mem_univ (rLast hd))
      have hsum_eq : (∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal ((initV0 (a0 := a0) (a1 := a1) F ∘ σ) r) (Sum.inr (Sum.inr q))) =
          ∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (F.1 (σ r)) q :=
        Finset.sum_congr rfl fun _ _ => rfl
      have hval : (F.1 (σ (rLast hd)) q).1 = visBoxVal (F.1 (σ (rLast hd))) q := rfl
      rw [hsum_eq, hval]; omega
    by_cases hcs : c = cStar d
    · subst hcs
      have hfst : ∀ σ : Equiv.Perm (Fin d),
          (mkLevelVisStar hm ⟨2 * m, by omega⟩ (initC0 d ∘ σ) (initV0 (a0 := a0) (a1 := a1) F ∘ σ) (rLast hd)).1.1 = 2 * m :=
        fun _ => rfl
      simp only [↓reduceIte, hfst, htc_cstar, htd_eq, true_and]
      have hlm : levelMass d m ⟨2 * m, by omega⟩ = (d : ℚ) := by
        unfold levelMass; simp [show 2 * m ≠ 0 by omega]
      rw [hlm]
      -- Use slot-permutation symmetry (`σ ↦ τ.trans σ`) to compute the sum!
      let S (r : Fin d) : ℚ :=
        ∑ σ : Equiv.Perm (Fin d), if F.1 (σ r) = z then (d : ℚ) / (Nat.factorial d : ℚ) else 0
      have hS_symm : ∀ r : Fin d, S r = S (rLast hd) := fun r => by
        let τ : Equiv.Perm (Fin d) := Equiv.swap r (rLast hd)
        refine Finset.sum_bij (fun σ _ => τ.trans σ) (fun _ _ => Finset.mem_univ _)
          (fun σ₁ _ σ₂ _ h => Equiv.ext fun x => by
            have := Equiv.congr_fun h (τ x); simp [τ] at this; exact this)
          (fun σ _ => ⟨τ.trans σ, Finset.mem_univ _, Equiv.ext fun x => by simp [τ]⟩)
          (fun σ _ => by simp [τ])
      have hsum_r : (∑ r : Fin d, S r) = (d : ℚ) * bVec z F := by
        unfold S
        rw [Finset.sum_comm]
        have hinner : ∀ σ : Equiv.Perm (Fin d),
            (∑ r : Fin d, if F.1 (σ r) = z then (d : ℚ) / (Nat.factorial d : ℚ) else 0) =
            bVec z F * ((d : ℚ) / (Nat.factorial d : ℚ)) := fun σ => by
          rw [Equiv.sum_comp σ (fun k : Fin d => if F.1 k = z then (d : ℚ) / (Nat.factorial d : ℚ) else 0)]
          simp [bVec, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have hfac : (Nat.factorial d : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
        field_simp [hfac]
      have hleft : (∑ r : Fin d, S r) = (d : ℚ) * S (rLast hd) := by
        simp_rw [hS_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hleft] at hsum_r
      have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      exact mul_left_cancel₀ hdne hsum_r
    · simp only [hcs, ↓reduceIte, htc_cstar, Ne.symm hcs, false_and, and_false, Finset.sum_const_zero]
      rfl
  · intro j _ hj
    have hne : j.1 ≠ 2 * m := fun h => hj (Fin.ext h)
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => hne h.1
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem initChargeT0_side_diff {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) :
    (initChargeT0 hd hm a0 a1 g).val
      ⟨sideSet (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec false,
        isClopen_sideSet _ false⟩ -
    (initChargeT0 hd hm a0 a1 g).val
      ⟨sideSet (partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec true,
        isClopen_sideSet _ true⟩ = oneVec := by
  funext F
  simp only [Pi.sub_apply, oneVec]
  change (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge.val ⟨_, isClopen_sideSet _ false⟩ -
    (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge.val ⟨_, isClopen_sideSet _ true⟩ = 1
  have hfac : (Nat.factorial d : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hSide : ∀ s : Bool,
      (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge.val ⟨_, isClopen_sideSet _ s⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => levelSide false j = s), levelMass d m j := by
    intro s
    change (initBalancedStarsT0 hd hm a0 a1 g F).mkTreeMarkovCharge.val
      ⟨{x | levelSide false ((partialBlockSpec d hd m hm a0 a1 g false).visTreeSpec.bareStarAt x.1.1 RWord.nil).1 = s},
        isClopen_sideSet _ s⟩ = _
    rw [initBalancedStarsT0_rootStar_sum hd hm a0 a1 g F
      (fun st => levelSide false st.1 = s) (isClopen_sideSet _ s)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : levelSide false j = s
    · simp only [mkLevelVisStar, hs, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hfac]
    · simp [mkLevelVisStar, hs]
  rw [hSide false, hSide true]
  have hf : Finset.univ.filter (fun j : Fin (2 * m + 1) => levelSide false j = false) =
      Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 = 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, levelSide]
    by_cases h : j.1 % 2 = 0 <;> simp [h]
  have ht : Finset.univ.filter (fun j : Fin (2 * m + 1) => levelSide false j = true) =
      Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 % 2 ≠ 0) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, levelSide]
    rcases Nat.mod_two_eq_zero_or_one j.1 with h | h <;> simp [h]
  rw [hf, ht]
  exact sum_levelMass_even_sub_odd (by omega) m


end Charges
end Paper3
