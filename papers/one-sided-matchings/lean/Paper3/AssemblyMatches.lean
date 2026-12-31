import Paper3.AssemblyCharges

/-!
# Paper 3, §7.1: `MatchBundle` and iterated Lemma B.1 addition of all new matchings
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssemblyProof

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

def xStarTheta (z : GBox g) : Theta0 hd hm aT0 aT1 aU0 aU1 g :=
  (cell0_nonempty hd hm aT0 aT1 aU0 aU1 g (cStarClass hd) z).choose

theorem xStarTheta_mem (z : GBox g) :
    xStarTheta hd hm aT0 aT1 aU0 aU1 g z ∈ (cell0 hd hm aT0 aT1 aU0 aU1 g (cStarClass hd) z).1 :=
  (cell0_nonempty hd hm aT0 aT1 aU0 aU1 g (cStarClass hd) z).choose_spec

def xStarPt {P : Type} [TopologicalSpace P] (z : GBox g) :
    AssembledV hd hm aT0 aT1 aU0 aU1 g P :=
  (embJ0 hd hm aT0 aT1 aU0 aU1 g).toFun (xStarTheta hd hm aT0 aT1 aU0 aU1 g z)

theorem xStarPt_mem {P : Type} [TopologicalSpace P] (z : GBox g) :
    xStarPt hd hm aT0 aT1 aU0 aU1 g (P := P) z ∈
      ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g (cStarClass hd) z)).1 :=
  ⟨xStarTheta hd hm aT0 aT1 aU0 aU1 g z, xStarTheta_mem hd hm aT0 aT1 aU0 aU1 g z, rfl⟩

theorem xStarPt_in_alphaDom {P : Type} [TopologicalSpace P] (z : GBox g) :
    xStarPt hd hm aT0 aT1 aU0 aU1 g (P := P) z ∈
      (newDom hd hm aT0 aT1 aU0 aU1 g (P := P) (NewIdx.alpha (cStarClass hd) z)).1 := by
  dsimp only [newDom]; split_ifs
  · exact Or.inr (xStarPt_mem hd hm aT0 aT1 aU0 aU1 g z)
  · exact xStarPt_mem hd hm aT0 aT1 aU0 aU1 g z

def newChargeDom (C : ChargeBundle hd hm aT0 aT1 aU0 aU1 g) (idx : NewIdx d hd g) :
    ClopenCharge (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1 (ChargeVec g) :=
  match idx with
  | .alpha c z =>
      if hc : c = cStarClass hd then
        (C.μV.restrict (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).1
          (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).2).subPointMass
          ⟨xStarPt hd hm aT0 aT1 aU0 aU1 g z, hc ▸ xStarPt_in_alphaDom hd hm aT0 aT1 aU0 aU1 g z⟩ (bVec z)
      else C.μV.restrict (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).1
        (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).2
  | idx' => C.μV.restrict (newDom hd hm aT0 aT1 aU0 aU1 g idx').1 (newDom hd hm aT0 aT1 aU0 aU1 g idx').2

def newChargeRng (C : ChargeBundle hd hm aT0 aT1 aU0 aU1 g) (idx : NewIdx d hd g) :
    ClopenCharge (newRng hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1 (ChargeVec g) :=
  C.μV.restrict (newRng hd hm aT0 aT1 aU0 aU1 g idx).1 (newRng hd hm aT0 aT1 aU0 aU1 g idx).2

structure MatchBundle where
  C : ChargeBundle hd hm aT0 aT1 aU0 aU1 g
  newEquiv : ∀ idx : NewIdx d hd g,
    (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1 ≃ₜ
    (newRng hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1
  hNewMatch_pres : ∀ idx, (newChargeDom hd hm aT0 aT1 aU0 aU1 g C idx).Preserves
    (newChargeRng hd hm aT0 aT1 aU0 aU1 g C idx) (newEquiv idx)
  hForAll : IsForestFamily (Sum.elim (baseM hd hm aT0 aT1 aU0 aU1 g C.L_Q)
    (fun idx => ⟨newDom hd hm aT0 aT1 aU0 aU1 g idx, newRng hd hm aT0 aT1 aU0 aU1 g idx,
      newDisj hd hm aT0 aT1 aU0 aU1 g idx, newEquiv idx⟩))

abbrev MatchBundle.newMatch {d m : ℕ} [NeZero d] {hd : 3 ≤ d} {hm : 1 ≤ m}
    {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
    (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) (idx : NewIdx d hd g) :
    NamedMatching (AssembledV hd hm aT0 aT1 aU0 aU1 g B.C.P) :=
  ⟨newDom hd hm aT0 aT1 aU0 aU1 g idx, newRng hd hm aT0 aT1 aU0 aU1 g idx,
   newDisj hd hm aT0 aT1 aU0 aU1 g idx, B.newEquiv idx⟩

abbrev MatchBundle.MAll {d m : ℕ} [NeZero d] {hd : 3 ≤ d} {hm : 1 ≤ m}
    {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
    (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    BaseIdx d ⊕ NewIdx d hd g → NamedMatching (AssembledV hd hm aT0 aT1 aU0 aU1 g B.C.P) :=
  Sum.elim (baseM hd hm aT0 aT1 aU0 aU1 g B.C.L_Q) B.newMatch

theorem MatchBundle.hMAll0 {d m : ℕ} [NeZero d] {hd : 3 ≤ d} {hm : 1 ≤ m}
    {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
    (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ i, (B.MAll i).dom.1 ⊆ {x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = false} := by
  rintro (i | idx); exact baseM_dom_side hd hm aT0 aT1 aU0 aU1 g B.C.L_Q i
  exact newDom_side hd hm aT0 aT1 aU0 aU1 g idx

theorem MatchBundle.hMAll1 {d m : ℕ} [NeZero d] {hd : 3 ≤ d} {hm : 1 ≤ m}
    {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
    (B : MatchBundle hd hm aT0 aT1 aU0 aU1 g) :
    ∀ i, (B.MAll i).rng.1 ⊆ {x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = true} := by
  rintro (i | idx); exact baseM_rng_side hd hm aT0 aT1 aU0 aU1 g B.C.L_Q i
  exact newRng_side hd hm aT0 aT1 aU0 aU1 g idx

theorem exists_matchBundle :
    Nonempty (MatchBundle hd hm aT0 aT1 aU0 aU1 g) := by
  obtain ⟨C⟩ := exists_chargeBundle hd hm aT0 aT1 aU0 aU1 g
  have : CompactSpace (AssembledV hd hm aT0 aT1 aU0 aU1 g C.P) := C.hVC.compact
  have : TopologicalSpace.MetrizableSpace (AssembledV hd hm aT0 aT1 aU0 aU1 g C.P) := C.hVC.metrizable
  have hNewDom_ne : ∀ idx, (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1.Nonempty := fun idx => by
    cases idx with
    | rj0 _ c z => obtain ⟨t, ht⟩ := cell0_nonempty hd hm aT0 aT1 aU0 aU1 g c z; exact ⟨_, t, ht, rfl⟩
    | rj1 _ c z => obtain ⟨t, ht⟩ := cell1_nonempty hd hm aT0 aT1 aU0 aU1 g c z; exact ⟨_, t, ht, rfl⟩
    | qExtra _ => obtain ⟨q⟩ := C.hPC.nonempty; exact ⟨_, q, rfl⟩
    | beta => obtain ⟨q⟩ := C.hPC.nonempty; exact ⟨_, q, rfl⟩
    | gamma => obtain ⟨t, _⟩ := cell0_nonempty hd hm aT0 aT1 aU0 aU1 g (cStarClass hd) (visBoxZero g); exact ⟨_, t, rfl⟩
    | alpha c z =>
      obtain ⟨t, ht⟩ := cell0_nonempty hd hm aT0 aT1 aU0 aU1 g c z
      dsimp only [newDom]; split_ifs
      · exact ⟨_, Or.inr ⟨t, ht, rfl⟩⟩
      · exact ⟨_, t, ht, rfl⟩
  have hNewRng_ne : ∀ idx, (newRng hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1.Nonempty := fun idx => by
    cases idx with
    | rj0 _ c z => obtain ⟨t, ht⟩ := cell0_nonempty hd hm aT0 aT1 aU0 aU1 g c z; exact ⟨_, t, ht, rfl⟩
    | rj1 _ c z => obtain ⟨t, ht⟩ := cell1_nonempty hd hm aT0 aT1 aU0 aU1 g c z; exact ⟨_, t, ht, rfl⟩
    | qExtra _ => obtain ⟨q⟩ := C.hPC.nonempty; exact ⟨_, q, rfl⟩
    | beta => obtain ⟨t, _⟩ := cell0_nonempty hd hm aT0 aT1 aU0 aU1 g (cStarClass hd) (visBoxZero g); exact ⟨_, Or.inl ⟨t, rfl⟩⟩
    | gamma => obtain ⟨q⟩ := C.hPC.nonempty; exact ⟨_, q, rfl⟩
    | alpha c z => obtain ⟨t, ht⟩ := cell1_nonempty hd hm aT0 aT1 aU0 aU1 g c z; exact ⟨_, t, ht, rfl⟩
  have hNewDom_cantor : ∀ idx, IsCantor (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1 := fun idx =>
    isCantor_of_isClopen C.hVC (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).2 (hNewDom_ne idx)
  have hNewRng_cantor : ∀ idx, IsCantor (newRng hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).1 := fun idx =>
    isCantor_of_isClopen C.hVC (newRng hd hm aT0 aT1 aU0 aU1 g (P := C.P) idx).2 (hNewRng_ne idx)
  have hNewChargeDom_fill : ∀ idx, (newChargeDom hd hm aT0 aT1 aU0 aU1 g C idx).Filling := fun idx => by
    cases idx with
    | rj0 k c z => exact C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.rj0 k c z)).2
    | rj1 k c z => exact C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.rj1 k c z)).2
    | qExtra k => exact C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.qExtra k)).2
    | beta => exact C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g NewIdx.beta).2
    | gamma => exact C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g NewIdx.gamma).2
    | alpha c z =>
      dsimp only [newChargeDom]; split_ifs with hc
      · exact (C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).2).subPointMass _ _
      · exact C.hFV.restrict _ (newDom hd hm aT0 aT1 aU0 aU1 g (NewIdx.alpha c z)).2
  have hNewChargeRng_fill : ∀ idx, (newChargeRng hd hm aT0 aT1 aU0 aU1 g C idx).Filling := fun idx =>
    C.hFV.restrict _ (newRng hd hm aT0 aT1 aU0 aU1 g idx).2
  have hNewTot : ∀ idx, (newChargeDom hd hm aT0 aT1 aU0 aU1 g C idx).total =
      (newChargeRng hd hm aT0 aT1 aU0 aU1 g C idx).total := fun idx => by
    cases idx with
    | rj0 _ c z =>
      dsimp only [newChargeDom, newChargeRng]
      rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total]
      dsimp only [newDom, newRng]
      rw [C.hμV_J0, C.hμV_R1]
    | rj1 _ c z =>
      dsimp only [newChargeDom, newChargeRng]
      rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total]
      dsimp only [newDom, newRng]
      rw [C.hμV_R0, C.hμV_J1]
    | qExtra _ =>
      dsimp only [newChargeDom, newChargeRng]
      rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total]
      dsimp only [newDom, newRng]
      rw [C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
          ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen).1 =
          ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
        C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
          ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen).1 =
          ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
        C.hμV_Q0, C.hμV_Q1]
    | beta =>
      dsimp only [newChargeDom, newChargeRng]
      rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total]
      dsimp only [newDom, newRng]
      have hQ0 : C.μV.val ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen) = (d : ℚ) • oneVec := by
        rw [C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
            _ = ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
          C.hμV_Q0]; exact C.hTotQ
      have hR1 : C.μV.val ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen) = (d : ℚ) • oneVec := by
        rw [C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
            _ = ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
          C.hμV_R1]; exact C.hμTheta0_total
      have hJ1 : C.μV.val ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen) = 0 := by
        rw [C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
            _ = ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
          C.hμV_J1]; exact C.hμTheta1_total
      have hdj : Disjoint ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen).1
          ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen).1 :=
        Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
      rw [hQ0, C.μV.add_disjoint _ _ hdj, hR1, hJ1, add_zero]
    | gamma =>
      dsimp only [newChargeDom, newChargeRng]
      rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total]
      dsimp only [newDom, newRng]
      have hJ0 : C.μV.val ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen) = (d : ℚ) • oneVec := by
        rw [C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
            _ = ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
          C.hμV_J0]; exact C.hμTheta0_total
      have hQ1 : C.μV.val ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).rangeClopen) = (d : ℚ) • oneVec := by
        rw [C.μV.val_congr (by simp [ClopenEmb.rangeClopen, ClopenEmb.imageClopen] :
            _ = ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen ⟨Set.univ, isClopen_univ⟩).1),
          C.hμV_Q1]; exact C.hTotQ
      rw [hJ0, hQ1]
    | alpha c z =>
      have hdomVal : C.μV.val (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) (NewIdx.alpha c z)) =
          if c.1 = cStar d then bVec z else 0 := by
        by_cases hz : z = visBoxZero g
        · subst hz
          have hdj : Disjoint ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1
              ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c (visBoxZero g))).1 :=
            Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
          have heq : (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) (NewIdx.alpha c (visBoxZero g))).1 =
              ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen (slice1 hd hm aT0 aT1 aU0 aU1 g c)).1 ∪
              ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c (visBoxZero g))).1 := by
            simp [newDom]
          rw [C.μV.val_eq_of_eq _ (((embR0 ..).imageClopen _).2.union ((embJ0 ..).imageClopen _).2) heq,
              C.μV.add_disjoint _ _ hdj, C.hμV_R0, C.hμV_J0, C.hμTheta1_slice c, C.hμTheta0_cell c (visBoxZero g), zero_add]
        · have heq : (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) (NewIdx.alpha c z)).1 =
              ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := C.P)).imageClopen (cell0 hd hm aT0 aT1 aU0 aU1 g c z)).1 := by
            simp [newDom, hz]
          rw [C.μV.val_congr heq, C.hμV_J0, C.hμTheta0_cell c z]
      have hrngVal : C.μV.val (newRng hd hm aT0 aT1 aU0 aU1 g (P := C.P) (NewIdx.alpha c z)) = 0 := by
        dsimp only [newRng]; rw [C.hμV_J1, C.hμTheta1_cell c z]
      dsimp only [newChargeDom, newChargeRng]; split_ifs with hc
      · have hsub := ClopenCharge.subPointMass_apply
          (C.μV.restrict (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) (NewIdx.alpha c z)).1
            (newDom hd hm aT0 aT1 aU0 aU1 g (P := C.P) (NewIdx.alpha c z)).2)
          ⟨xStarPt hd hm aT0 aT1 aU0 aU1 g z, hc ▸ xStarPt_in_alphaDom hd hm aT0 aT1 aU0 aU1 g z⟩ (bVec z)
          ⟨Set.univ, isClopen_univ⟩
        simp only [Set.mem_univ, ↓reduceIte] at hsub
        change ((C.μV.restrict _ _).subPointMass _ (bVec z)).val ⟨Set.univ, isClopen_univ⟩ =
          (C.μV.restrict _ _).total
        rw [hsub]
        change (C.μV.restrict _ _).total - bVec z = (C.μV.restrict _ _).total
        rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total, hdomVal, hrngVal]
        have hcs : c.1 = cStar d := congrArg Subtype.val hc
        simp [hcs]
      · rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total, hdomVal, hrngVal]
        have hne : c.1 ≠ cStar d := fun h => hc (Subtype.ext h)
        simp [hne]
  -- Step 4: Invoke `lemmaB1_add_many` via `eNew : NewIdx d hd g ≃ Fin N`!
  let eNew := Fintype.equivFin (NewIdx d hd g)
  obtain ⟨fFin, hPresFin, hForFin⟩ := lemmaB1_add_many C.hVC.clopenBasis
    (baseM hd hm aT0 aT1 aU0 aU1 g C.L_Q) (isForestFamily_baseM hd hm aT0 aT1 aU0 aU1 g C.L_Q C.hAperQ)
    (fun k => newDom hd hm aT0 aT1 aU0 aU1 g (eNew.symm k))
    (fun k => newRng hd hm aT0 aT1 aU0 aU1 g (eNew.symm k))
    (fun k => newDisj hd hm aT0 aT1 aU0 aU1 g (eNew.symm k))
    (fun k => hNewDom_cantor (eNew.symm k)) (fun k => hNewRng_cantor (eNew.symm k))
    (fun k => newChargeDom hd hm aT0 aT1 aU0 aU1 g C (eNew.symm k))
    (fun k => newChargeRng hd hm aT0 aT1 aU0 aU1 g C (eNew.symm k))
    (fun k => hNewChargeDom_fill (eNew.symm k)) (fun k => hNewChargeRng_fill (eNew.symm k))
    (fun k => hNewTot (eNew.symm k))
  obtain ⟨newEquiv, hNewMatch_pres, hNewMatch_val⟩ := reindex_homeo_preserves eNew
    (fun idx => newDom hd hm aT0 aT1 aU0 aU1 g idx)
    (fun idx => newRng hd hm aT0 aT1 aU0 aU1 g idx)
    (fun idx => newChargeDom hd hm aT0 aT1 aU0 aU1 g C idx)
    (fun idx => newChargeRng hd hm aT0 aT1 aU0 aU1 g C idx)
    fFin hPresFin
  have hForAll : IsForestFamily (Sum.elim (baseM hd hm aT0 aT1 aU0 aU1 g C.L_Q)
      (fun idx => ⟨newDom hd hm aT0 aT1 aU0 aU1 g idx, newRng hd hm aT0 aT1 aU0 aU1 g idx,
        newDisj hd hm aT0 aT1 aU0 aU1 g idx, newEquiv idx⟩)) := by
    let eSum : BaseIdx d ⊕ NewIdx d hd g ≃ BaseIdx d ⊕ Fin (Fintype.card (NewIdx d hd g)) :=
      Equiv.sumCongr (Equiv.refl _) eNew
    have hEq : Sum.elim (baseM hd hm aT0 aT1 aU0 aU1 g C.L_Q)
        (fun idx => ⟨newDom hd hm aT0 aT1 aU0 aU1 g idx, newRng hd hm aT0 aT1 aU0 aU1 g idx,
          newDisj hd hm aT0 aT1 aU0 aU1 g idx, newEquiv idx⟩) =
        Sum.elim (baseM hd hm aT0 aT1 aU0 aU1 g C.L_Q)
          (fun k => ⟨newDom hd hm aT0 aT1 aU0 aU1 g (eNew.symm k),
            newRng hd hm aT0 aT1 aU0 aU1 g (eNew.symm k),
            newDisj hd hm aT0 aT1 aU0 aU1 g (eNew.symm k), fFin k⟩) ∘ eSum := by
      funext x
      rcases x with i | idx
      · rfl
      · dsimp only [eSum, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
        refine namedMatching_ext
          (congrArg (newDom hd hm aT0 aT1 aU0 aU1 g) (eNew.symm_apply_apply idx).symm)
          (congrArg (newRng hd hm aT0 aT1 aU0 aU1 g) (eNew.symm_apply_apply idx).symm)
          (fun z h1 h2 => ?_)
        exact hNewMatch_val idx ⟨z, h1⟩
    rw [hEq]
    exact isForestFamily_comp_equiv _ eSum hForFin
  exact ⟨⟨C, newEquiv, hNewMatch_pres, hForAll⟩⟩


end ConcreteAssemblyProof
end Assembly
end Paper3
