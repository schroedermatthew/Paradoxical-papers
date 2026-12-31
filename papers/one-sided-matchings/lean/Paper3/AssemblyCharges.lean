import Paper3.AssemblyBundle

/-!
# Paper 3, §7.1: `ChargeBundle` and existence of matched filling vector charges across all components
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

structure ChargeBundle where
  P : Type
  [topP : TopologicalSpace P]
  hPC : IsCantor P
  hVC : IsCantor (AssembledV hd hm aT0 aT1 aU0 aU1 g P)
  L_Q : P ≃ₜ P
  μQ : ClopenCharge P (ChargeVec g)
  hTotQ : μQ.total = (d : ℚ) • oneVec
  hPresQ : μQ.Preserves μQ L_Q
  hMinQ : ∀ (q : P) (U : Set P), IsOpen U → U.Nonempty → ∃ n : ℕ, L_Q^[n] q ∈ U ∨ L_Q.symm^[n] q ∈ U
  hAperQ : ∀ (q : P) (n : ℕ), 0 < n → L_Q^[n] q ≠ q
  μT0 : ClopenCharge (SpT0 hd hm aT0 aT1 g) (ChargeVec g)
  μT1 : ClopenCharge (SpT1 hd hm aT0 aT1 g) (ChargeVec g)
  μU0 : ClopenCharge (SpU0 hd hm aU0 aU1 g) (ChargeVec g)
  μU1 : ClopenCharge (SpU1 hd hm aU0 aU1 g) (ChargeVec g)
  μTheta0 : ClopenCharge (Theta0 hd hm aT0 aT1 aU0 aU1 g) (ChargeVec g)
  μTheta1 : ClopenCharge (Theta1 hd hm aT0 aT1 aU0 aU1 g) (ChargeVec g)
  μV : ClopenCharge (AssembledV hd hm aT0 aT1 aU0 aU1 g P) (ChargeVec g)
  hFV : μV.Filling
  hIT0 : ∀ c, μT0.Preserves μT0 ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c)
  hIT1 : ∀ c, μT1.Preserves μT1 ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c)
  hIU0 : ∀ c, μU0.Preserves μU0 ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c)
  hIU1 : ∀ c, μU1.Preserves μU1 ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c)
  hμV_T0 : ∀ U, μV.val ((embT0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μT0.val U
  hμV_T1 : ∀ U, μV.val ((embT1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μT1.val U
  hμV_U0 : ∀ U, μV.val ((embU0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μU0.val U
  hμV_U1 : ∀ U, μV.val ((embU1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μU1.val U
  hμV_R1 : ∀ U, μV.val ((embR1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta0.val U
  hμV_R0 : ∀ U, μV.val ((embR0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta1.val U
  hμV_J0 : ∀ U, μV.val ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta0.val U
  hμV_J1 : ∀ U, μV.val ((embJ1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta1.val U
  hμV_Q0 : ∀ U, μV.val ((embQ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μQ.val U
  hμV_Q1 : ∀ U, μV.val ((embQ1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μQ.val U
  hμV_Old0 : ∀ U, μV.val ((embOld0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta0.val U
  hμV_Old1 : ∀ U, μV.val ((embOld1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta1.val U
  hμTheta0_cell : ∀ (c : ColClass d hd) (z : GBox g),
    μTheta0.val (cell0 hd hm aT0 aT1 aU0 aU1 g c z) = if c.1 = cStar d then bVec z else 0
  hμTheta1_cell : ∀ (c : ColClass d hd) (z : GBox g),
    μTheta1.val (cell1 hd hm aT0 aT1 aU0 aU1 g c z) = 0
  hμTheta1_slice : ∀ c : ColClass d hd, μTheta1.val (slice1 hd hm aT0 aT1 aU0 aU1 g c) = 0
  hμTheta0_total : μTheta0.total = (d : ℚ) • oneVec
  hμTheta1_total : μTheta1.total = 0
  hSideDiff_V :
    μV.val ⟨{x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = false}, (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g).isClopen_fiber false⟩ -
    μV.val ⟨{x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = true}, (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g).isClopen_fiber true⟩ =
    oneVec

attribute [instance] ChargeBundle.topP

theorem exists_chargeBundle :
    Nonempty (ChargeBundle hd hm aT0 aT1 aU0 aU1 g) := by
  -- Step 1: Obtain filling charges on `(T₀, T₁, U₀, U₁)` (§6) and the central space `(P, μQ, L_Q)` (Appendix B.2)!
  obtain ⟨μT0, μT1, μU0, μU1, hFT0, hFT1, hFU0, hFU1, hIT0, hIT1, hIU0, hIU1,
      hCT0, hCT1, hCU0, hCU1, hDiffT0, hSideT1, hSideU0, hSideU1⟩ :=
    exists_filling_partial_charges hd hm aT0 aT1 aU0 aU1 g
  obtain ⟨P, topP, μQ, L_Q, hPC, hFQ, hTotQ, hPresQ, hMinQ, hAperQ⟩ :=
    exists_minimal_center_space (ChargeVec g) ((d : ℚ) • oneVec)
  let : TopologicalSpace P := topP
  have hVC : IsCantor (AssembledV hd hm aT0 aT1 aU0 aU1 g P) := isCantor_assembledV hd hm aT0 aT1 aU0 aU1 g hPC
  -- Step 2: Assemble the global filling charge `μV : ClopenCharge AssembledV (ChargeVec g)`!
  let μTheta0 : ClopenCharge (Theta0 hd hm aT0 aT1 aU0 aU1 g) (ChargeVec g) :=
    (μT0.restrict (termSetT hd hm aT0 aT1 g false) (isClopen_termSetT hd hm aT0 aT1 g false)).sum
    (μU0.restrict (termSetU hd hm aU0 aU1 g false) (isClopen_termSetU hd hm aU0 aU1 g false))
  let μTheta1 : ClopenCharge (Theta1 hd hm aT0 aT1 aU0 aU1 g) (ChargeVec g) :=
    (μT1.restrict (termSetT hd hm aT0 aT1 g true) (isClopen_termSetT hd hm aT0 aT1 g true)).sum
    (μU1.restrict (termSetU hd hm aU0 aU1 g true) (isClopen_termSetU hd hm aU0 aU1 g true))
  let μOld : ClopenCharge (OldSpace hd hm aT0 aT1 aU0 aU1 g) (ChargeVec g) :=
    (μT0.sum μT1).sum (μU0.sum μU1)
  let μAux : ClopenCharge (AuxRJ hd hm aT0 aT1 aU0 aU1 g) (ChargeVec g) :=
    (μTheta0.sum μTheta1).sum (μTheta0.sum μTheta1)
  let μV : ClopenCharge (AssembledV hd hm aT0 aT1 aU0 aU1 g P) (ChargeVec g) :=
    μOld.sum (μAux.sum (μQ.sum μQ))
  have hFTheta0 : μTheta0.Filling := (hFT0.restrict _ _).sum (hFU0.restrict _ _)
  have hFTheta1 : μTheta1.Filling := (hFT1.restrict _ _).sum (hFU1.restrict _ _)
  have hFV : μV.Filling :=
    ((hFT0.sum hFT1).sum (hFU0.sum hFU1)).sum (((hFTheta0.sum hFTheta1).sum (hFTheta0.sum hFTheta1)).sum (hFQ.sum hFQ))
  -- Exact evaluation helpers for `μV` on each summand!
  let mkInl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (U : {S : Set A // IsClopen S}) :
      {S : Set (A ⊕ B) // IsClopen S} :=
    ⟨Sum.inl '' U.1, ⟨IsClosedEmbedding.isClosedMap .inl _ U.2.isClosed, IsOpenEmbedding.isOpenMap .inl _ U.2.isOpen⟩⟩
  let mkInr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (U : {S : Set B // IsClopen S}) :
      {S : Set (A ⊕ B) // IsClopen S} :=
    ⟨Sum.inr '' U.1, ⟨IsClosedEmbedding.isClosedMap .inr _ U.2.isClosed, IsOpenEmbedding.isOpenMap .inr _ U.2.isOpen⟩⟩
  have hμV_T0 : ∀ U : {S : Set (SpT0 hd hm aT0 aT1 g) // IsClopen S},
      μV.val ((embT0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μT0.val U := fun U => by
    let U1 := mkInl (B := SpT1 hd hm aT0 aT1 g) U
    let U2 := mkInl (B := SpU0 hd hm aU0 aU1 g ⊕ SpU1 hd hm aU0 aU1 g) U1
    have hEq : ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inl '' U2.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inl (Sum.inl a), ⟨Sum.inl a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inl μOld _ U2).trans
      ((clopenCharge_sum_val_inl (μT0.sum μT1) (μU0.sum μU1) U1).trans (clopenCharge_sum_val_inl μT0 μT1 U)))
  have hμV_T1 : ∀ U : {S : Set (SpT1 hd hm aT0 aT1 g) // IsClopen S},
      μV.val ((embT1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μT1.val U := fun U => by
    let U1 := mkInr (A := SpT0 hd hm aT0 aT1 g) U
    let U2 := mkInl (B := SpU0 hd hm aU0 aU1 g ⊕ SpU1 hd hm aU0 aU1 g) U1
    have hEq : ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inl '' U2.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inl (Sum.inr a), ⟨Sum.inr a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inl μOld _ U2).trans
      ((clopenCharge_sum_val_inl (μT0.sum μT1) (μU0.sum μU1) U1).trans (clopenCharge_sum_val_inr μT0 μT1 U)))
  have hμV_U0 : ∀ U : {S : Set (SpU0 hd hm aU0 aU1 g) // IsClopen S},
      μV.val ((embU0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μU0.val U := fun U => by
    let U1 := mkInl (B := SpU1 hd hm aU0 aU1 g) U
    let U2 := mkInr (A := SpT0 hd hm aT0 aT1 g ⊕ SpT1 hd hm aT0 aT1 g) U1
    have hEq : ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inl '' U2.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inr (Sum.inl a), ⟨Sum.inl a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inl μOld _ U2).trans
      ((clopenCharge_sum_val_inr (μT0.sum μT1) (μU0.sum μU1) U1).trans (clopenCharge_sum_val_inl μU0 μU1 U)))
  have hμV_U1 : ∀ U : {S : Set (SpU1 hd hm aU0 aU1 g) // IsClopen S},
      μV.val ((embU1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μU1.val U := fun U => by
    let U1 := mkInr (A := SpU0 hd hm aU0 aU1 g) U
    let U2 := mkInr (A := SpT0 hd hm aT0 aT1 g ⊕ SpT1 hd hm aT0 aT1 g) U1
    have hEq : ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inl '' U2.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inr (Sum.inr a), ⟨Sum.inr a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inl μOld _ U2).trans
      ((clopenCharge_sum_val_inr (μT0.sum μT1) (μU0.sum μU1) U1).trans (clopenCharge_sum_val_inr μU0 μU1 U)))
  have hμV_R1 : ∀ U : {S : Set (Theta0 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S},
      μV.val ((embR1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta0.val U := fun U => by
    let U1 := mkInl (B := Theta1 hd hm aT0 aT1 aU0 aU1 g) U
    let U2 := mkInl (B := Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) U1
    let U3 := mkInl (B := P ⊕ P) U2
    have hEq : ((embR1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inr '' U3.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inl (Sum.inl (Sum.inl a)), ⟨Sum.inl (Sum.inl a), ⟨Sum.inl a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inr μOld _ U3).trans
      ((clopenCharge_sum_val_inl μAux _ U2).trans ((clopenCharge_sum_val_inl (μTheta0.sum μTheta1) _ U1).trans
        (clopenCharge_sum_val_inl μTheta0 μTheta1 U))))
  have hμV_R0 : ∀ U : {S : Set (Theta1 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S},
      μV.val ((embR0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta1.val U := fun U => by
    let U1 := mkInr (A := Theta0 hd hm aT0 aT1 aU0 aU1 g) U
    let U2 := mkInl (B := Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) U1
    let U3 := mkInl (B := P ⊕ P) U2
    have hEq : ((embR0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inr '' U3.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inl (Sum.inl (Sum.inr a)), ⟨Sum.inl (Sum.inr a), ⟨Sum.inr a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inr μOld _ U3).trans
      ((clopenCharge_sum_val_inl μAux _ U2).trans ((clopenCharge_sum_val_inl (μTheta0.sum μTheta1) _ U1).trans
        (clopenCharge_sum_val_inr μTheta0 μTheta1 U))))
  have hμV_J0 : ∀ U : {S : Set (Theta0 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S},
      μV.val ((embJ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta0.val U := fun U => by
    let U1 := mkInl (B := Theta1 hd hm aT0 aT1 aU0 aU1 g) U
    let U2 := mkInr (A := Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) U1
    let U3 := mkInl (B := P ⊕ P) U2
    have hEq : ((embJ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inr '' U3.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inl (Sum.inr (Sum.inl a)), ⟨Sum.inr (Sum.inl a), ⟨Sum.inl a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inr μOld _ U3).trans
      ((clopenCharge_sum_val_inl μAux _ U2).trans ((clopenCharge_sum_val_inr (μTheta0.sum μTheta1) _ U1).trans
        (clopenCharge_sum_val_inl μTheta0 μTheta1 U))))
  have hμV_J1 : ∀ U : {S : Set (Theta1 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S},
      μV.val ((embJ1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta1.val U := fun U => by
    let U1 := mkInr (A := Theta0 hd hm aT0 aT1 aU0 aU1 g) U
    let U2 := mkInr (A := Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) U1
    let U3 := mkInl (B := P ⊕ P) U2
    have hEq : ((embJ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inr '' U3.1 := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨Sum.inl (Sum.inr (Sum.inr a)), ⟨Sum.inr (Sum.inr a), ⟨Sum.inr a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inr μOld _ U3).trans
      ((clopenCharge_sum_val_inl μAux _ U2).trans ((clopenCharge_sum_val_inr (μTheta0.sum μTheta1) _ U1).trans
        (clopenCharge_sum_val_inr μTheta0 μTheta1 U))))
  have hμV_Q0 : ∀ U : {S : Set P // IsClopen S},
      μV.val ((embQ0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μQ.val U := fun U => by
    let U1 := mkInl (B := P) U
    let U2 := mkInr (A := AuxRJ hd hm aT0 aT1 aU0 aU1 g) U1
    have hEq : ((embQ0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inr '' U2.1 := by
      ext x; simp [U2, U1, mkInl, mkInr, embQ0, ClopenEmb.imageClopen, ClopenEmb.comp, ClopenEmb.inl, ClopenEmb.inr]
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inr μOld _ U2).trans
      ((clopenCharge_sum_val_inr μAux _ U1).trans (clopenCharge_sum_val_inl μQ μQ U)))
  have hμV_Q1 : ∀ U : {S : Set P // IsClopen S},
      μV.val ((embQ1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μQ.val U := fun U => by
    let U1 := mkInr (A := P) U
    let U2 := mkInr (A := AuxRJ hd hm aT0 aT1 aU0 aU1 g) U1
    have hEq : ((embQ1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 = Sum.inr '' U2.1 := by
      ext x; simp [U2, U1, mkInr, embQ1, ClopenEmb.imageClopen, ClopenEmb.comp, ClopenEmb.inr]
    exact (μV.val_congr hEq).trans ((clopenCharge_sum_val_inr μOld _ U2).trans
      ((clopenCharge_sum_val_inr μAux _ U1).trans (clopenCharge_sum_val_inr μQ μQ U)))
  have hμV_Old0 : ∀ U : {S : Set (Theta0 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S},
      μV.val ((embOld0 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta0.val U := fun U => by
    let UT : {S : Set (SpT0 hd hm aT0 aT1 g) // IsClopen S} :=
      ⟨Subtype.val '' (Sum.inl ⁻¹' U.1),
        ⟨(isClopen_termSetT hd hm aT0 aT1 g false).isClosed.isClosedMap_subtypeVal _ (U.2.isClosed.preimage continuous_inl),
         (isClopen_termSetT hd hm aT0 aT1 g false).isOpen.isOpenMap_subtypeVal _ (U.2.isOpen.preimage continuous_inl)⟩⟩
    let UU : {S : Set (SpU0 hd hm aU0 aU1 g) // IsClopen S} :=
      ⟨Subtype.val '' (Sum.inr ⁻¹' U.1),
        ⟨(isClopen_termSetU hd hm aU0 aU1 g false).isClosed.isClosedMap_subtypeVal _ (U.2.isClosed.preimage continuous_inr),
         (isClopen_termSetU hd hm aU0 aU1 g false).isOpen.isOpenMap_subtypeVal _ (U.2.isOpen.preimage continuous_inr)⟩⟩
    have hEq : ((embOld0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 =
        ((embT0 hd hm aT0 aT1 aU0 aU1 g).imageClopen UT).1 ∪ ((embU0 hd hm aT0 aT1 aU0 aU1 g).imageClopen UU).1 := by
      ext x; simp only [embOld0, embT0, embU0, UT, UU, ClopenEmb.imageClopen, ClopenEmb.sum,
        ClopenEmb.comp, ClopenEmb.inl, ClopenEmb.inr, ClopenEmb.subtype, Set.mem_image, Set.mem_union]
      constructor
      · rintro ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hU, rfl⟩
        · exact Or.inl ⟨a, ⟨⟨a, ha⟩, hU, rfl⟩, rfl⟩
        · exact Or.inr ⟨a, ⟨⟨a, ha⟩, hU, rfl⟩, rfl⟩
      · rintro (⟨a, ⟨⟨a', ha'⟩, hU, rfl⟩, rfl⟩ | ⟨a, ⟨⟨a', ha'⟩, hU, rfl⟩, rfl⟩)
        · exact ⟨Sum.inl ⟨a', ha'⟩, hU, rfl⟩
        · exact ⟨Sum.inr ⟨a', ha'⟩, hU, rfl⟩
    have hdj : Disjoint ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UT).1
        ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UU).1 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    rw [μV.val_eq_of_eq _ (((embT0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UT).2.union
      ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UU).2) hEq,
      μV.add_disjoint ((embT0 ..).imageClopen UT) ((embU0 ..).imageClopen UU) hdj, hμV_T0 UT, hμV_U0 UU]
    rfl
  have hμV_Old1 : ∀ U : {S : Set (Theta1 hd hm aT0 aT1 aU0 aU1 g) // IsClopen S},
      μV.val ((embOld1 hd hm aT0 aT1 aU0 aU1 g).imageClopen U) = μTheta1.val U := fun U => by
    let UT : {S : Set (SpT1 hd hm aT0 aT1 g) // IsClopen S} :=
      ⟨Subtype.val '' (Sum.inl ⁻¹' U.1),
        ⟨(isClopen_termSetT hd hm aT0 aT1 g true).isClosed.isClosedMap_subtypeVal _ (U.2.isClosed.preimage continuous_inl),
         (isClopen_termSetT hd hm aT0 aT1 g true).isOpen.isOpenMap_subtypeVal _ (U.2.isOpen.preimage continuous_inl)⟩⟩
    let UU : {S : Set (SpU1 hd hm aU0 aU1 g) // IsClopen S} :=
      ⟨Subtype.val '' (Sum.inr ⁻¹' U.1),
        ⟨(isClopen_termSetU hd hm aU0 aU1 g true).isClosed.isClosedMap_subtypeVal _ (U.2.isClosed.preimage continuous_inr),
         (isClopen_termSetU hd hm aU0 aU1 g true).isOpen.isOpenMap_subtypeVal _ (U.2.isOpen.preimage continuous_inr)⟩⟩
    have hEq : ((embOld1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen U).1 =
        ((embT1 hd hm aT0 aT1 aU0 aU1 g).imageClopen UT).1 ∪ ((embU1 hd hm aT0 aT1 aU0 aU1 g).imageClopen UU).1 := by
      ext x; simp only [embOld1, embT1, embU1, UT, UU, ClopenEmb.imageClopen, ClopenEmb.sum,
        ClopenEmb.comp, ClopenEmb.inl, ClopenEmb.inr, ClopenEmb.subtype, Set.mem_image, Set.mem_union]
      constructor
      · rintro ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hU, rfl⟩
        · exact Or.inl ⟨a, ⟨⟨a, ha⟩, hU, rfl⟩, rfl⟩
        · exact Or.inr ⟨a, ⟨⟨a, ha⟩, hU, rfl⟩, rfl⟩
      · rintro (⟨a, ⟨⟨a', ha'⟩, hU, rfl⟩, rfl⟩ | ⟨a, ⟨⟨a', ha'⟩, hU, rfl⟩, rfl⟩)
        · exact ⟨Sum.inl ⟨a', ha'⟩, hU, rfl⟩
        · exact ⟨Sum.inr ⟨a', ha'⟩, hU, rfl⟩
    have hdj : Disjoint ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UT).1
        ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UU).1 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    rw [μV.val_eq_of_eq _ (((embT1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UT).2.union
      ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := P)).imageClopen UU).2) hEq,
      μV.add_disjoint ((embT1 ..).imageClopen UT) ((embU1 ..).imageClopen UU) hdj, hμV_T1 UT, hμV_U1 UU]
    rfl
  -- Exact cell, slice, and total charges of `μTheta0` and `μTheta1`!
  have hμTheta0_cell : ∀ (c : ColClass d hd) (z : GBox g),
      μTheta0.val (cell0 hd hm aT0 aT1 aU0 aU1 g c z) = if c.1 = cStar d then bVec z else 0 := fun c z => by
    have h1 : Subtype.val '' (Sum.inl ⁻¹' (cell0 hd hm aT0 aT1 aU0 aU1 g c z).1) =
        termCellT hd hm aT0 aT1 g false c.1 z := by
      ext x; simp only [Set.mem_image, cell0, theta0Color, theta0Deficit,
        termCellT, termSetT, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨hc, hz⟩, hax⟩ => hax ▸ ⟨ha, hc, hz⟩, fun ⟨ha, hc, hz⟩ => ⟨⟨x, ha⟩, ⟨hc, hz⟩, rfl⟩⟩
    have h2 : Subtype.val '' (Sum.inr ⁻¹' (cell0 hd hm aT0 aT1 aU0 aU1 g c z).1) =
        termCellU hd hm aU0 aU1 g false c.1 z := by
      ext x; simp only [Set.mem_image, cell0, theta0Color, theta0Deficit,
        termCellU, termSetU, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨hc, hz⟩, hax⟩ => hax ▸ ⟨ha, hc, hz⟩, fun ⟨ha, hc, hz⟩ => ⟨⟨x, ha⟩, ⟨hc, hz⟩, rfl⟩⟩
    exact (congrArg₂ (· + ·)
      ((μT0.val_congr h1).trans (hCT0 c.1 z))
      ((μU0.val_congr h2).trans (hCU0 c.1 z))).trans (add_zero _)
  have hμTheta1_cell : ∀ (c : ColClass d hd) (z : GBox g),
      μTheta1.val (cell1 hd hm aT0 aT1 aU0 aU1 g c z) = 0 := fun c z => by
    have h1 : Subtype.val '' (Sum.inl ⁻¹' (cell1 hd hm aT0 aT1 aU0 aU1 g c z).1) =
        termCellT hd hm aT0 aT1 g true c.1 z := by
      ext x; simp only [Set.mem_image, cell1, theta1Color, theta1Deficit,
        termCellT, termSetT, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨hc, hz⟩, hax⟩ => hax ▸ ⟨ha, hc, hz⟩, fun ⟨ha, hc, hz⟩ => ⟨⟨x, ha⟩, ⟨hc, hz⟩, rfl⟩⟩
    have h2 : Subtype.val '' (Sum.inr ⁻¹' (cell1 hd hm aT0 aT1 aU0 aU1 g c z).1) =
        termCellU hd hm aU0 aU1 g true c.1 z := by
      ext x; simp only [Set.mem_image, cell1, theta1Color, theta1Deficit,
        termCellU, termSetU, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨hc, hz⟩, hax⟩ => hax ▸ ⟨ha, hc, hz⟩, fun ⟨ha, hc, hz⟩ => ⟨⟨x, ha⟩, ⟨hc, hz⟩, rfl⟩⟩
    exact (congrArg₂ (· + ·)
      ((μT1.val_congr h1).trans (hCT1 c.1 z))
      ((μU1.val_congr h2).trans (hCU1 c.1 z))).trans (add_zero _)
  have hμTheta1_slice : ∀ c : ColClass d hd, μTheta1.val (slice1 hd hm aT0 aT1 aU0 aU1 g c) = 0 := fun c => by
    have hun : (slice1 hd hm aT0 aT1 aU0 aU1 g c).1 = ⋃ z ∈ (Finset.univ : Finset (GBox g)), (cell1 hd hm aT0 aT1 aU0 aU1 g c z).1 := by
      ext t; simp only [slice1, cell1, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      exact ⟨fun hc => ⟨theta1Deficit hd hm aT0 aT1 aU0 aU1 g t, hc, rfl⟩, fun ⟨_, hc, _⟩ => hc⟩
    rw [μTheta1.val_eq_of_eq _ (isClopen_biUnion_finset fun z _ => (cell1 hd hm aT0 aT1 aU0 aU1 g c z).2) hun,
        μTheta1.sum_biUnion Finset.univ (fun z => cell1 hd hm aT0 aT1 aU0 aU1 g c z)
          (fun z₁ _ z₂ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.2.symm.trans h2.2))]
    exact Finset.sum_eq_zero fun z _ => hμTheta1_cell c z
  have hμTheta0_total : μTheta0.total = (d : ℚ) • oneVec := by
    have hun : (Set.univ : Set (Theta0 hd hm aT0 aT1 aU0 aU1 g)) =
        ⋃ p ∈ (Finset.univ : Finset (ColClass d hd × GBox g)), (cell0 hd hm aT0 aT1 aU0 aU1 g p.1 p.2).1 := by
      ext t; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, true_iff, cell0, Set.mem_ofPred_eq]
      exact ⟨(⟨theta0Color hd hm aT0 aT1 aU0 aU1 g t, (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩,
        theta0Deficit hd hm aT0 aT1 aU0 aU1 g t), rfl, rfl⟩
    unfold ClopenCharge.total
    rw [μTheta0.val_eq_of_eq _ (isClopen_biUnion_finset fun p _ => (cell0 hd hm aT0 aT1 aU0 aU1 g p.1 p.2).2) hun,
        μTheta0.sum_biUnion Finset.univ (fun p : ColClass d hd × GBox g => cell0 hd hm aT0 aT1 aU0 aU1 g p.1 p.2)
          (fun p₁ _ p₂ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
            hne (Prod.ext (Subtype.ext (h1.1.symm.trans h2.1)) (h1.2.symm.trans h2.2)))]
    simp_rw [hμTheta0_cell]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨cStar d, cStar_ne_cThree hd⟩ : ColClass d hd)]
    · simp [sum_bVec]
    · intro c _ hne
      have hne' : c.1 ≠ cStar d := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hμTheta1_total : μTheta1.total = 0 := by
    have hun : (Set.univ : Set (Theta1 hd hm aT0 aT1 aU0 aU1 g)) =
        ⋃ c ∈ (Finset.univ : Finset (ColClass d hd)), (slice1 hd hm aT0 aT1 aU0 aU1 g c).1 := by
      ext t; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, true_iff, slice1, Set.mem_ofPred_eq]
      exact ⟨⟨theta1Color hd hm aT0 aT1 aU0 aU1 g t, (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g t).1⟩, rfl⟩
    unfold ClopenCharge.total
    rw [μTheta1.val_eq_of_eq _ (isClopen_biUnion_finset fun c _ => (slice1 hd hm aT0 aT1 aU0 aU1 g c).2) hun,
        μTheta1.sum_biUnion Finset.univ (fun c : ColClass d hd => slice1 hd hm aT0 aT1 aU0 aU1 g c)
          (fun c₁ _ c₂ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (Subtype.ext (h1.symm.trans h2)))]
    exact Finset.sum_eq_zero fun c _ => hμTheta1_slice c
  -- Side-difference total `μV(side 0) - μV(side 1) = oneVec`!
  have hSideDiff_V :
      μV.val ⟨{x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = false}, (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g).isClopen_fiber false⟩ -
      μV.val ⟨{x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = true}, (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g).isClopen_fiber true⟩ =
      oneVec := by
    -- Evaluate `μV` on each side cleanly by expanding `ClopenCharge.sum` step by step!
    have hSide_eval : ∀ (s : Bool),
        μV.val ⟨{x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = s}, (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g).isClopen_fiber s⟩ =
        μT0.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ + μT1.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ +
        (μU0.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ + μU1.val ⟨sideSet _ s, isClopen_sideSet _ s⟩) +
        (μTheta0.total + μTheta1.total + μQ.total) := fun s => by
      let S : {U : Set (AssembledV hd hm aT0 aT1 aU0 aU1 g P) // IsClopen U} :=
        ⟨{x | assembledSide hd hm aT0 aT1 aU0 aU1 g x = s}, (assembledSide_lc hd hm aT0 aT1 aU0 aU1 g).isClopen_fiber s⟩
      have hOld : μOld.val ⟨Sum.inl ⁻¹' S.1, S.2.preimage continuous_inl⟩ =
          μT0.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ + μT1.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ +
          (μU0.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ + μU1.val ⟨sideSet _ s, isClopen_sideSet _ s⟩) :=
        congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (μT0.val_congr (by ext x; rfl)) (μT1.val_congr (by ext x; rfl)))
          (congrArg₂ (· + ·) (μU0.val_congr (by ext x; rfl)) (μU1.val_congr (by ext x; rfl)))
      have hAuxQ : (μAux.sum (μQ.sum μQ)).val ⟨Sum.inr ⁻¹' S.1, S.2.preimage continuous_inr⟩ =
          μTheta0.total + μTheta1.total + μQ.total := by
        change ((μTheta0.val ⟨_, _⟩ + μTheta1.val ⟨_, _⟩) + (μTheta0.val ⟨_, _⟩ + μTheta1.val ⟨_, _⟩)) +
          (μQ.val ⟨_, _⟩ + μQ.val ⟨_, _⟩) = _
        have h0 {X : Type} [TopologicalSpace X] (ν : ClopenCharge X (ChargeVec g)) {A : Set X} (hA : IsClopen A)
            (h : ∀ x, x ∉ A) : ν.val ⟨A, hA⟩ = 0 :=
          (ν.val_eq_of_eq hA isClopen_empty (Set.eq_empty_iff_forall_notMem.mpr h)).trans ν.empty
        have h1 {X : Type} [TopologicalSpace X] (ν : ClopenCharge X (ChargeVec g)) {A : Set X} (hA : IsClopen A)
            (h : ∀ x, x ∈ A) : ν.val ⟨A, hA⟩ = ν.total :=
          ν.val_eq_of_eq hA isClopen_univ (Set.eq_univ_iff_forall.mpr h)
        cases s
        · rw [h0 μTheta0 _ (fun _ h => by cases h),
              h1 μTheta1 _ (fun _ => rfl),
              h1 μTheta0 _ (fun _ => rfl),
              h0 μTheta1 _ (fun _ h => by cases h),
              h1 μQ _ (fun _ => rfl),
              h0 μQ _ (fun _ h => by cases h)]
          abel
        · rw [h1 μTheta0 _ (fun _ => rfl),
              h0 μTheta1 _ (fun _ h => by cases h),
              h0 μTheta0 _ (fun _ h => by cases h),
              h1 μTheta1 _ (fun _ => rfl),
              h0 μQ _ (fun _ h => by cases h),
              h1 μQ _ (fun _ => rfl)]
          abel
      change μOld.val ⟨Sum.inl ⁻¹' S.1, S.2.preimage continuous_inl⟩ +
        (μAux.sum (μQ.sum μQ)).val ⟨Sum.inr ⁻¹' S.1, S.2.preimage continuous_inr⟩ = _
      rw [hOld, hAuxQ]
    rw [hSide_eval false, hSide_eval true, hSideT1 false, hSideT1 true, hSideU0 false, hSideU0 true,
        hSideU1 false, hSideU1 true]
    have := hDiffT0
    abel_nf at this ⊢
    exact this
  exact ⟨⟨P, hPC, hVC, L_Q, μQ, hTotQ, hPresQ, hMinQ, hAperQ,
    μT0, μT1, μU0, μU1, μTheta0, μTheta1, μV, hFV, hIT0, hIT1, hIU0, hIU1,
    hμV_T0, hμV_T1, hμV_U0, hμV_U1, hμV_R1, hμV_R0, hμV_J0, hμV_J1, hμV_Q0, hμV_Q1,
    hμV_Old0, hμV_Old1, hμTheta0_cell, hμTheta1_cell, hμTheta1_slice,
    hμTheta0_total, hμTheta1_total, hSideDiff_V⟩⟩


end ConcreteAssemblyProof
end Assembly
end Paper3
