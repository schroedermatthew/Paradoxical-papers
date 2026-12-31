import Paper11.StarSpace

/-!
# Paper 11: what each arm must preserve (Section 10.1, formula (9))

An arm at side `0` carries the mass and the first charge, and it changes the second charge by a multiple of the indicator function of the set `L = F × Z`. We put this change into the
charge of the centers. With this adjusted charge the centers and the ends of the arm have the same totals.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

/-- The point of the first extra layer over a point of `L = F × Z`. -/
def flag (v : X.F × Cube) : X.Cell := ((X.lay 0, v.1), v.2)

theorem continuous_flag : Continuous X.flag := (continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd

theorem flag_mem (v : X.F × Cube) : X.flag v ∈ X.arm false 0 := ⟨X.lay_ne 0, X.F_idx _ _ v.1.2⟩

open Classical in
/-- The indicator function of a clopen set. -/
noncomputable def ind' {W K : Type*} [TopologicalSpace W] [Zero K] [One K] {U : Set W} (hU : IsClopen U) : LocallyConstant W K :=
  ⟨fun w => if w ∈ U then 1 else 0, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    by_cases h : w ∈ U
    · filter_upwards [hU.2.mem_nhds h] with w' h'; rw [ite_eq_left h, ite_eq_left h']
    · filter_upwards [hU.1.isOpen_compl.mem_nhds h] with w' h'; rw [ite_eq_right h, ite_eq_right h']⟩

open Classical in
/-- The charge `Δ`: the indicator function of the part of `L` in a clopen set. -/
noncomputable def mark : Charge X.Cell (Charges X.K p.Fam X.F) where
  toFun U := if h : IsClopen U then (0, ind' (h.preimage X.continuous_flag)) else 0
  union' U V hU hV hd := by
    rw [dite_eq_left (hU.union hV), dite_eq_left hU, dite_eq_left hV]
    refine Prod.ext (add_zero _).symm (LocallyConstant.ext fun v => ?_)
    have e1 : ∀ {W : Set X.Cell} (hW : IsClopen W), (ind' (K := X.K) (hW.preimage X.continuous_flag)) v = if X.flag v ∈ W then 1 else 0 := fun _ => rfl
    change (ind' (K := X.K) ((hU.union hV).preimage X.continuous_flag)) v = (ind' (K := X.K) (hU.preimage X.continuous_flag)) v + (ind' (K := X.K) (hV.preimage X.continuous_flag)) v
    rw [e1 (hU.union hV), e1 hU, e1 hV]
    by_cases h1 : X.flag v ∈ U
    · have h2 : X.flag v ∉ V := disjoint_left.1 hd h1
      rw [ite_eq_left (show X.flag v ∈ U ∪ V from Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : X.flag v ∈ V
      · rw [ite_eq_left (show X.flag v ∈ U ∪ V from Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (show X.flag v ∉ U ∪ V from fun h => h.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]

open Classical in
theorem mark_apply {U : Set X.Cell} (hU : IsClopen U) (v : X.F × Cube) : (X.mark U).2 v = if X.flag v ∈ U then 1 else 0 := by
  rw [show X.mark U = (0, ind' (hU.preimage X.continuous_flag)) from dite_eq_left hU]; rfl

theorem mark_fst (U : Set X.Cell) : (X.mark U).1 = 0 := by
  by_cases hU : IsClopen U
  · rw [show X.mark U = (0, ind' (hU.preimage X.continuous_flag)) from dite_eq_left hU]
  · rw [show X.mark U = 0 from dite_eq_right hU]; rfl

theorem mark_of_disjoint {U : Set X.Cell} (hU : IsClopen U) (h : ∀ v, X.flag v ∉ U) : X.mark U = 0 := by
  refine Prod.ext (X.mark_fst U) ?_
  ext v
  rw [X.mark_apply hU, ite_eq_right (h v)]; rfl

theorem mark_of_forall {U : Set X.Cell} (hU : IsClopen U) (h : ∀ v, X.flag v ∈ U) : X.mark U = (0, LocallyConstant.const _ 1) := by
  refine Prod.ext (X.mark_fst U) ?_
  ext v
  rw [X.mark_apply hU, ite_eq_left (h v)]; rfl

/-- A multiple of `Δ`. -/
noncomputable def markr (r : X.K) : Charge X.Cell (Charges X.K p.Fam X.F) := X.mark.map (DistribSMul.toAddMonoidHom _ r)

theorem markr_apply (r : X.K) (U : Set X.Cell) : X.markr r U = r • X.mark U := rfl

/-- The charge on the layers with a multiple of `Δ`. -/
noncomputable def cellVal (r : X.K) : Charge X.Cell X.Val := X.withCube X.S.kkPair (X.markr r)

theorem kk_pos {U : Set (Fin (X.S.L + 1) × X.S.B.P)} (hU : IsClopen U) (hne : U.Nonempty) : 0 < (X.S.kkPair U).1 := X.S.fillsOn_kkPair.pos U (subset_univ _) hU hne

/-- **Lemma 15 on the layers**, with any multiple of `Δ`. -/
theorem fillsOn_cellVal (r : X.K) : FillsOn (X.cellVal r) univ := by
  refine X.fillsOn_withCube (fun U hU hne => X.kk_pos hU hne) fun A C hA hne hC _ => ?_
  obtain ⟨⟨l, x⟩, hx⟩ := hne
  -- a part of the layer that avoids the closed set
  have h1 : IsOpen {y | (l, y) ∈ A} := hA.2.preimage (Continuous.prodMk_right l)
  obtain ⟨V, hVs, hV, hVne, hVF⟩ := X.F_thin _ h1 ⟨x, hx⟩
  have hVc : IsClopen (({l} : Set (Fin (X.S.L + 1))) ×ˢ V) := (isClopen_discrete {l}).prod hV
  refine ⟨{l} ×ˢ V, ?_, hVc, (singleton_nonempty l).prod hVne, fun U hU hUc => ?_⟩
  · rintro ⟨l', y⟩ ⟨hl, hy⟩
    obtain rfl : l' = l := hl
    exact hVs hy
  · rw [markr_apply, X.mark_of_disjoint hUc, smul_zero]
    exact fun v hv => disjoint_left.1 hVF (hU hv).1.2 v.1.2

/-- The charge on the product part. -/
noncomputable def prodVal : Charge (X.S.Y × Cube) X.Val := X.withCube X.S.κ 0

/-- **Lemma 15 on the product.** -/
theorem fillsOn_prodVal : FillsOn X.prodVal univ :=
  X.fillsOn_withCube (fun U hU hne => X.S.fillsOn.pos U (subset_univ _) hU hne) fun A _ hA hne _ _ => ⟨A, Subset.rfl, hA, hne, fun _ _ _ => rfl⟩

/-- The product charge on a copy of the layers. -/
theorem prodVal_kk (s : Bool) {U : Set X.Cell} (hU : IsClopen U) : X.prodVal (Prod.map (X.S.kk s) id '' U) = X.cellVal 0 U := by
  classical
  let κ₁ : Charge X.Cell X.Val := X.prodVal.pull (X.emb_kk' s).inj fun U hU => (X.emb_kk' s).isClopen_image hU
  refine Charge.ext_rect (μ := κ₁) (μ' := X.cellVal 0) (fun A C hA hC => ?_) hU
  change X.withCube X.S.κ 0 (Prod.map (X.S.kk s) id '' (A ×ˢ C)) = _
  rw [prodMap_image_prod, image_id, X.withCube_rect _ _ ((X.S.emb_kk s).isClopen_image hA), Frame.κ_kk, cellVal, X.withCube_rect _ _ hA, markr_apply, zero_smul]; rfl

/-! ### The charges on the whole space -/

/-- The multiple of `Δ` for the centers on side `e`. -/
noncomputable def sideMul (e : Bool) (r : X.K) : X.K := if e then 0 else r

/-- The charges on the parts, with a multiple of `Δ` on the centers of side `0`. -/
noncomputable def partVal (r : X.K) : ∀ a, Charge (X.CarV a) X.Val
  | none => X.prodVal
  | some e => (X.cellVal (sideMul X e r)).pull (X.emb_val e).inj fun _ hU => (X.emb_val e).isClopen_image hU

/-- **The three charges on the new vertex space**, with a multiple `r` of `Δ` on the centers of side `0`. For `r = 0` this is the triple `(ν, μ, Θ)`. -/
noncomputable def val (r : X.K) : Charge X.V X.Val := Charge.sigma (X.partVal r)

theorem val_up (r : X.K) (U : Set (X.S.Y × Cube)) : X.val r (X.up '' U) = X.prodVal U := Charge.sigma_image (X.partVal r) none U
theorem val_ce (r : X.K) (e : Bool) (U : Set (X.Ctr e)) : X.val r (X.ce e '' U) = X.cellVal (sideMul X e r) (Subtype.val '' U) :=
  Charge.sigma_image (X.partVal r) (some e) U

/-- The centers on side `e` over a set of points of the layers. -/
def cs (e : Bool) (U : Set X.Cell) : Set X.V := X.ce e '' (Subtype.val ⁻¹' U)

theorem isClopen_cs (e : Bool) {U : Set X.Cell} (hU : IsClopen U) : IsClopen (X.cs e U) := (X.emb_ce e).isClopen_image (hU.preimage (X.emb_val e).cont)

theorem cs_mono (e : Bool) {U W : Set X.Cell} (h : U ⊆ W) : X.cs e U ⊆ X.cs e W := image_mono (preimage_mono h)

theorem val_cs (r : X.K) (e : Bool) (U : Set X.Cell) : X.val r (X.cs e U) = X.cellVal (sideMul X e r) (X.arm e 0 ∩ U) := by
  rw [cs, val_ce, Subtype.image_preimage_coe]

theorem val_la (r : X.K) (e : Bool) {U : Set X.Cell} (hU : IsClopen U) : X.val r (X.la e '' U) = X.cellVal 0 U := by
  rw [show X.la e '' U = X.up '' (Prod.map (X.S.kk (!e)) id '' U) from by rw [← image_comp]; rfl, val_up, X.prodVal_kk _ hU]

/-- **Lemma 15.** The charges are filling, with any multiple of `Δ`. -/
theorem fillsOn_val (r : X.K) : FillsOn (X.val r) univ := by
  have h1 : ∀ a, FillsOn (X.partVal r a) univ := fun a => by
    match a with
    | none => exact X.fillsOn_prodVal
    | some e =>
      refine FillsOn.pull (X.emb_val e).inj (X.emb_val e).cont (fun _ hU => (X.emb_val e).isClopen_image hU) ?_
      exact (X.fillsOn_cellVal _).mono (subset_univ _)
  have h2 : (univ : Set X.V) = ⋃ a, Sigma.mk a '' (univ : Set (X.CarV a)) := by
    ext v
    exact ⟨fun _ => mem_iUnion.2 ⟨v.1, ⟨v.2, mem_univ _, rfl⟩⟩, fun _ => mem_univ _⟩
  rw [h2]
  refine FillsOn.iUnion (fun a => (ClopenEmb.sigmaMk (A := X.CarV) a).isClopen_image isClopen_univ) (fun a b hab => ?_) fun a => FillsOn.sigma (h1 a)
  refine disjoint_left.2 ?_
  rintro _ ⟨v, -, rfl⟩ ⟨v', -, h⟩
  exact hab (congrArg Sigma.fst h).symm

/-! ### The totals -/

/-- The difference of the coefficients of an arm and of the first arm, for the centers on side `0`. -/
noncomputable def shift (e : Bool) (j : Fin p.d) : X.K := if e then 0 else ((coef n j - coef n (0 : Fin p.d) : ℤ) : X.K)

theorem cellVal_apply (r : X.K) {U : Set X.Cell} (hU : IsClopen U) : X.cellVal r U = X.cellVal 0 U + (0, r • X.mark U) := by
  classical
  let κ₁ : Charge X.Cell X.Val := X.cellVal 0 + (X.markr r).map (AddMonoidHom.inr _ _)
  refine Charge.ext_rect (μ := X.cellVal r) (μ' := κ₁) (fun A C hA hC => ?_) hU
  change X.withCube _ _ (A ×ˢ C) = X.withCube _ _ (A ×ˢ C) + (0, X.markr r (A ×ˢ C))
  rw [X.withCube_rect _ _ hA, X.withCube_rect _ _ hA, markr_apply, markr_apply, zero_smul]
  refine Prod.ext (add_zero _).symm ?_
  change _ + _ + _ = _ + 0 + _ + r • X.mark (A ×ˢ C)
  rw [add_zero, add_right_comm]

/-- The points of the layers that the arm `j` uses over the half `b` of the new coordinate. -/
def armSec (e : Bool) (j : Fin p.d) (b : Bool) : Set (Fin (X.S.L + 1) × X.S.B.P) := {x | x.1 ≠ 0 ∧ (if e then X.num x.1 else X.idx b x) = j}

theorem isClopen_armSec (e : Bool) (j : Fin p.d) (b : Bool) : IsClopen (X.armSec e j b) := by
  have h1 : IsClopen {x : Fin (X.S.L + 1) × X.S.B.P | x.1 ≠ 0} := (isClopen_discrete {(0 : Fin (X.S.L + 1))}ᶜ).preimage continuous_fst
  cases e
  · exact h1.inter ((X.idx_lc b).isClopen_fiber j)
  · exact h1.inter ((((IsLocallyConstant.iff_continuous _).2 (continuous_fst (X := Fin (X.S.L + 1)) (Y := X.S.B.P))).comp X.num).isClopen_fiber j)

/-- The ends of an arm are two rectangles over the two halves. -/
theorem arm_eq (e : Bool) (j : Fin p.d) (C : Set Cube) :
    X.arm e j ∩ univ ×ˢ C = X.armSec e j true ×ˢ (C ∩ half true) ∪ X.armSec e j false ×ˢ (C ∩ half false) := by
  ext ⟨x, ω⟩
  change (x.1 ≠ 0 ∧ (if e then X.num x.1 else X.idx (ω 0) x) = j) ∧ True ∧ ω ∈ C ↔ (_ ∧ ω ∈ C ∧ ω 0 = true) ∨ (_ ∧ ω ∈ C ∧ ω 0 = false)
  cases ω 0
  · exact ⟨fun h => Or.inr ⟨h.1, h.2.2, rfl⟩, fun h => h.elim (fun h' => Bool.noConfusion h'.2.2) fun h' => ⟨h'.1, trivial, h'.2.1⟩⟩
  · exact ⟨fun h => Or.inl ⟨h.1, h.2.2, rfl⟩, fun h => h.elim (fun h' => ⟨h'.1, trivial, h'.2.1⟩) fun h' => Bool.noConfusion h'.2.2⟩

/-- The mass and the first charge of these points. -/
theorem kkPair_armSec (e : Bool) (j : Fin p.d) (b : Bool) :
    X.S.kkPair (X.armSec e j b) = ((bracket p.d : X.K) + (if e then 0 else (coef n j : X.K) * (sgn X.K b * X.ε)), -(p.d : ℚ) • p.one) := by
  cases e
  · exact X.idx_mass b j
  · have h3 : X.armSec true j b = Prod.mk (X.lay j) '' univ := by
      ext ⟨l, x⟩
      constructor
      · rintro ⟨h4, h5⟩
        have h6 : X.num l = j := h5
        exact ⟨x, mem_univ _, Prod.ext (by rw [← h6, X.lay_num l h4]) rfl⟩
      · rintro ⟨y, -, h4⟩
        have h5 : X.lay j = l := congrArg Prod.fst h4
        exact ⟨by rw [← h5]; exact X.lay_ne j, by rw [← h5]; exact X.num_lay j⟩
    rw [h3, Frame.kkPair_layer, Frame.total_layer]
    exact Prod.ext (add_zero _).symm rfl

/-- The value of the set of the ends of an arm: the table of Section 10.1. -/
theorem total_arm (e : Bool) (j : Fin p.d) : X.cellVal 0 (X.arm e j) =
    ((bracket p.d : X.K), X.widen (-(p.d : ℚ) • p.one) + (0, LocallyConstant.const _ (if e then 0 else (coef n j : X.K)))) := by
  classical
  have h0 : ∀ (b : Bool), X.N.ρ (half b) = 1 / 2 := fun b => by rw [NewCoord.ρ, X.N.halves]
  have hκ : ∀ b, (X.N.κ (half b)).2 = (0, LocallyConstant.const _ (sgn X.K b * (2 * X.ε)⁻¹)) := fun b => by rw [X.N.halves]
  have hε : X.ε ≠ 0 := X.ε_pos.ne'
  let A : Bool → Set (Fin (X.S.L + 1) × X.S.B.P) := X.armSec e j
  have hA : ∀ b, IsClopen (A b) := X.isClopen_armSec e j
  have h1 : X.arm e j = A true ×ˢ half true ∪ A false ×ˢ half false := by
    have h := X.arm_eq e j univ
    rwa [univ_prod_univ, inter_univ, univ_inter, univ_inter] at h
  have hd : Disjoint (A true ×ˢ half true) (A false ×ˢ half false) := disjoint_left.2 fun v h h' => disjoint_left.1 half_disjoint h.2 h'.2
  have h2 : ∀ b, X.S.kkPair (A b) = ((bracket p.d : X.K) + (if e then 0 else (coef n j : X.K) * (sgn X.K b * X.ε)), -(p.d : ℚ) • p.one) := X.kkPair_armSec e j
  have h3 : ∀ b, X.cellVal 0 (A b ×ˢ half b) = ((X.S.kkPair (A b)).1 * (1 / 2), (if X.ω₀ ∈ half b then X.widen (-(p.d : ℚ) • p.one) else 0) +
      (0, LocallyConstant.const _ ((X.S.kkPair (A b)).1 * (sgn X.K b * (2 * X.ε)⁻¹)))) := fun b => by
    rw [cellVal, X.withCube_rect _ _ (hA b), markr_apply, zero_smul, add_zero, h0, hκ, h2]
    refine Prod.ext rfl (congrArg₂ (· + ·) rfl (Prod.ext (smul_zero _) ?_))
    ext v; rfl
  rw [h1, (X.cellVal 0).union ((hA true).prod (isClopen_half _)) ((hA false).prod (isClopen_half _)) hd, h3, h3, h2, h2]
  have h4 : (if X.ω₀ ∈ half true then X.widen (-(p.d : ℚ) • p.one) else 0) + (if X.ω₀ ∈ half false then X.widen (-(p.d : ℚ) • p.one) else 0) = X.widen (-(p.d : ℚ) • p.one) := by
    cases h : X.ω₀ 0
    · have h5 : X.ω₀ ∉ half true := fun h' => Bool.noConfusion (h.symm.trans h')
      have h6 : X.ω₀ ∈ half false := h
      rw [ite_eq_right h5, ite_eq_left h6, zero_add]
    · have h5 : X.ω₀ ∈ half true := h
      have h6 : X.ω₀ ∉ half false := fun h' => Bool.noConfusion (h.symm.trans h')
      rw [ite_eq_left h5, ite_eq_right h6, add_zero]
  refine Prod.ext ?_ ?_
  · change ((bracket p.d : X.K) + _) * (1 / 2) + ((bracket p.d : X.K) + _) * (1 / 2) = (bracket p.d : X.K)
    cases e
    · simp only [Bool.false_eq_true, ite_false, sgn, ite_true]; ring
    · simp only [ite_true]; ring
  · change (_ + _) + (_ + _) = _ + _
    rw [add_add_add_comm, h4]
    refine congrArg₂ (· + ·) rfl (Prod.ext (add_zero _) ?_)
    ext v
    congr 1
    change ((bracket p.d : X.K) + _) * (sgn X.K true * (2 * X.ε)⁻¹) + ((bracket p.d : X.K) + _) * (sgn X.K false * (2 * X.ε)⁻¹) = _
    cases e
    · simp only [Bool.false_eq_true, ite_false, sgn, ite_true, LocallyConstant.coe_const, Function.const_apply]
      field_simp; ring
    · simp only [Bool.false_eq_true, ite_false, sgn, ite_true, LocallyConstant.coe_const, Function.const_apply]
      ring

/-- **The totals agree.** The centers with the adjusted charge and the ends of the arm have the same value. -/
theorem total_eq (e : Bool) (j : Fin p.d) : X.val (X.shift e j) (range (X.ce e)) = X.val 0 (X.la e '' X.arm e j) := by
  rw [← image_univ, val_ce, X.val_la 0 e (X.isClopen_arm e j), image_univ, Subtype.range_coe, X.cellVal_apply _ (X.isClopen_arm e 0), total_arm, total_arm]
  cases e
  · have h1 : X.mark (X.arm false 0) = (0, LocallyConstant.const _ 1) := X.mark_of_forall (X.isClopen_arm _ _) X.flag_mem
    rw [h1]
    refine Prod.ext (add_zero _) ?_
    change _ + _ + _ = _ + _
    rw [add_assoc]
    refine congrArg₂ (· + ·) rfl (Prod.ext ((zero_add _).trans (smul_zero _)) ?_)
    ext v
    congr 1
    change (coef n (0 : Fin p.d) : X.K) + ((coef n j - coef n (0 : Fin p.d) : ℤ) : X.K) * 1 = (coef n j : X.K)
    push_cast; ring
  · refine Prod.ext (add_zero _) ?_
    change _ + _ + (0 : X.K) • _ = _ + _
    rw [zero_smul, add_zero]; rfl

end Star

end Paper11
