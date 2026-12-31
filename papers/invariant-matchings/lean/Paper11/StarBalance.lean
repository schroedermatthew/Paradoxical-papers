import Paper11.ClopenLists
import Paper11.StarGraph

/-!
# Paper 11: what the edges of the new graph preserve (Sections 10.1, 10.2 and 13.1)

Every edge preserves the mass. The arms carry the first charge, and the inherited edges carry the first charge except for `α`, which misses the charge `b_z` at the point
`(x*_z, ϖ_*)`. The difference of the first charges of the two sides is still the vector of ones.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

section Product

variable {W : Type} [TopologicalSpace W] [CompactSpace W]

/-- A map that carries one pair to another on a clopen set carries the products with the new coordinate. -/
theorem withCube_move {t : W → W} (ht : Continuous t) {P : Set W} (hP : IsClopen P) {κ κ' : Charge W X.S.Val} (h : ∀ A ⊆ P, IsClopen A → κ (t ⁻¹' A) = κ' A)
    {U : Set (W × Cube)} (hU : U ⊆ P ×ˢ univ) (hUc : IsClopen U) : X.withCube κ 0 (Prod.map t id ⁻¹' U) = X.withCube κ' 0 U := by
  classical
  have hPu : IsClopen (P ×ˢ (univ : Set Cube)) := hP.prod isClopen_univ
  have hc : Continuous (Prod.map t (id : Cube → Cube)) := ht.prodMap continuous_id
  let κ₁ : Charge (W × Cube) X.Val := ((X.withCube κ 0).push hc).on _ hPu
  let κ₂ : Charge (W × Cube) X.Val := (X.withCube κ' 0).on _ hPu
  have h1 : κ₁ U = κ₂ U := by
    refine Charge.ext_rect (fun A C hA hC => ?_) hUc
    change X.withCube κ 0 (Prod.map t id ⁻¹' (P ×ˢ univ ∩ A ×ˢ C)) = X.withCube κ' 0 (P ×ˢ univ ∩ A ×ˢ C)
    have h3 : P ×ˢ (univ : Set Cube) ∩ A ×ˢ C = (P ∩ A) ×ˢ C := by rw [prod_inter_prod, univ_inter]
    have h4 : Prod.map t (id : Cube → Cube) ⁻¹' ((P ∩ A) ×ˢ C) = (t ⁻¹' (P ∩ A)) ×ˢ C := rfl
    rw [h3, h4, X.withCube_rect _ _ ((hP.inter hA).preimage ht), X.withCube_rect _ _ (hP.inter hA), h _ inter_subset_left (hP.inter hA)]; rfl
  have h4 : κ₁ U = X.withCube κ 0 (Prod.map t id ⁻¹' U) := by
    change X.withCube κ 0 (Prod.map t id ⁻¹' (P ×ˢ univ ∩ U)) = _
    rw [inter_eq_right.2 hU]
  have h5 : κ₂ U = X.withCube κ' 0 U := by
    change X.withCube κ' 0 (P ×ˢ univ ∩ U) = _
    rw [inter_eq_right.2 hU]
  rw [← h4, h1, h5]

/-- The part of a value that a charge without mass adds. -/
noncomputable def lift₀ : X.S.Val →+ X.Val := (AddMonoidHom.inr X.K (Charges X.K p.Fam X.F)).comp (X.widen.comp (AddMonoidHom.snd _ _))

/-- A charge without mass is placed at the point `ϖ_*`. -/
theorem withCube_sub {κ δ : Charge W X.S.Val} (hδ : ∀ A, (δ A).1 = 0) {U : Set (W × Cube)} (hUc : IsClopen U) :
    X.withCube (κ - δ) 0 U = X.withCube κ 0 U - X.lift₀ (δ ((fun w => (w, X.ω₀)) ⁻¹' U)) := by
  classical
  let κ₂ : Charge (W × Cube) X.Val := X.withCube κ 0 - (δ.map X.lift₀).push (f := fun w => (w, X.ω₀)) (continuous_id.prodMk continuous_const)
  refine Charge.ext_rect (μ := X.withCube (κ - δ) 0) (μ' := κ₂) (fun A C hA hC => ?_) hUc
  change X.withCube (κ - δ) 0 (A ×ˢ C) = X.withCube κ 0 (A ×ˢ C) - X.lift₀ (δ ((fun w => (w, X.ω₀)) ⁻¹' (A ×ˢ C)))
  have h6 : ((κ - δ) A).1 = (κ A).1 := by change (κ A).1 - (δ A).1 = _; rw [hδ, sub_zero]
  have h7 : ((κ - δ) A).2 = (κ A).2 - (δ A).2 := rfl
  rw [X.withCube_rect _ _ hA, X.withCube_rect _ _ hA, h6, h7]
  by_cases hω : X.ω₀ ∈ C
  · have h8 : (fun w : W => (w, X.ω₀)) ⁻¹' (A ×ˢ C) = A := by ext y; simp [hω]
    rw [h8, ite_eq_left hω, ite_eq_left hω, map_sub]
    refine Prod.ext (sub_zero _).symm ?_
    change X.widen (κ A).2 - X.widen (δ A).2 + 0 + _ = X.widen (κ A).2 + 0 + _ - X.widen (δ A).2
    rw [add_zero, add_zero, sub_add_eq_add_sub]
  · have h8 : (fun w : W => (w, X.ω₀)) ⁻¹' (A ×ˢ C) = ∅ := by ext y; simp [hω]
    rw [h8, ite_eq_right hω, ite_eq_right hω, Charge.empty, map_zero, sub_zero]

end Product

variable (θ : X.Choices)

theorem t_preimage_up (i : NN p) (U : Set (X.S.Y × Cube)) : (X.sys θ).t (.inl (.inl i)) ⁻¹' (X.up '' U) = X.up '' (Prod.map (X.J.sys.t i) id ⁻¹' U) :=
  extendBy_preimage X.emb_up.inj _ U

/-- **The inherited edges** preserve the mass and both charges, except for `α`. -/
theorem val_inherited {i : NN p} (hi : i ≠ .inr .al) {U : Set X.V} (hU : U ⊆ (X.sys θ).act (.inl (.inl i))) (hUc : IsClopen U) :
    X.val 0 ((X.sys θ).t (.inl (.inl i)) ⁻¹' U) = X.val 0 U := by
  obtain ⟨U', rfl⟩ : ∃ U', U = X.up '' U' := ⟨X.up ⁻¹' U, (image_preimage_eq_of_subset fun v hv => by obtain ⟨y, -, h⟩ := hU hv; exact ⟨y, h⟩).symm⟩
  have hU' : IsClopen U' := by rw [← preimage_image_eq U' X.emb_up.inj]; exact hUc.preimage X.emb_up.cont
  rw [t_preimage_up, val_up, val_up]
  refine X.withCube_move (X.J.top.cont i) (X.J.top.clopen i) (fun A hA hAc => X.J.preserves i hi A hA hAc) (fun v hv => ⟨?_, mem_univ _⟩) hU'
  obtain ⟨y, hy, h⟩ := hU (mem_image_of_mem X.up hv)
  rw [← X.emb_up.inj h]; exact hy.1

/-- The point masses of `α` in the product. -/
theorem lift_defect (U : Set (X.S.Y × Cube)) : X.lift₀ (X.S.defect ((fun y => (y, X.ω₀)) ⁻¹' U)) =
    ∑ z, Charge.dirac (X.up (X.S.xx false false (X.S.starPt z), X.ω₀)) ((0 : X.K), X.widen (p.b z)) (X.up '' U) := by
  rw [Frame.defect, Charge.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : (X.S.xx false false (X.S.starPt z), X.ω₀) ∈ U
  · rw [Charge.dirac_of_mem (show X.S.xx false false (X.S.starPt z) ∈ (fun y => (y, X.ω₀)) ⁻¹' U from h), Charge.dirac_of_mem (mem_image_of_mem X.up h)]; rfl
  · rw [Charge.dirac_of_notMem (show X.S.xx false false (X.S.starPt z) ∉ (fun y => (y, X.ω₀)) ⁻¹' U from h),
      Charge.dirac_of_notMem fun h' => h ((X.emb_up.inj.mem_set_image).1 h')]
    exact map_zero _

/-- **The map `α`** misses the first charge `b_z` at the point `(x*_z, ϖ_*)` for each `z`. -/
theorem val_al {U : Set X.V} (hU : U ⊆ X.up '' (range (X.S.xx false false) ×ˢ univ)) (hUc : IsClopen U) :
    X.val 0 ((X.sys θ).t (.inl (.inl (.inr .al))) ⁻¹' U) = X.val 0 U - ∑ z, Charge.dirac (X.up (X.S.xx false false (X.S.starPt z), X.ω₀)) ((0 : X.K), X.widen (p.b z)) U := by
  obtain ⟨U', rfl⟩ : ∃ U', U = X.up '' U' := ⟨X.up ⁻¹' U, (image_preimage_eq_of_subset fun v hv => by obtain ⟨y, -, h⟩ := hU hv; exact ⟨y, h⟩).symm⟩
  have hU' : IsClopen U' := by rw [← preimage_image_eq U' X.emb_up.inj]; exact hUc.preimage X.emb_up.cont
  have hU'' : U' ⊆ range (X.S.xx false false) ×ˢ univ := fun v hv => by
    obtain ⟨y, hy, h⟩ := hU (mem_image_of_mem X.up hv)
    rwa [← X.emb_up.inj h]
  have h1 : X.withCube X.S.κ 0 (Prod.map (X.J.sys.t (.inr .al)) id ⁻¹' U') = X.withCube (X.S.κ - X.S.defect) 0 U' :=
    X.withCube_move (X.J.top.cont _) (X.S.emb_xx false false).isClopen_range (fun A hA hAc => X.J.carries .al A hA hAc) hU'' hU'
  rw [t_preimage_up, val_up, val_up]
  refine h1.trans ((X.withCube_sub X.S.defect_fst hU').trans (congrArg (X.prodVal U' - ·) ?_))
  exact X.lift_defect U'

/-! ### The arms -/

theorem shift_zero (e : Bool) : X.shift e 0 = 0 := by
  rw [shift]; split_ifs
  · rfl
  · rw [sub_self, Int.cast_zero]

/-- **Formula (9).** Each arm carries the adjusted charge of the centers. -/
theorem val_arm (e : Bool) (j : Fin p.d) {U : Set X.V} (hU : U ⊆ range (X.ce e)) (hUc : IsClopen U) :
    X.val 0 ((X.sys θ).t (armName e j) ⁻¹' U) = X.val (X.shift e j) U := by
  by_cases h : j = 0
  · subst h
    rw [armName_zero, shift_zero]
    refine carries_link (X.emb_ce e) (X.emb_first e) (fun c _ => X.ce_ne_la e e c _) (fun V hV => ?_) U hU hUc
    rw [first, image_comp, X.val_la 0 e ((X.emb_val e).isClopen_image hV), val_ce]
    congr 1
    cases e <;> rfl
  · rw [show armName e j = .inr (e, ⟨j, h⟩) from dite_eq_right h]
    exact (θ (e, ⟨j, h⟩)).2.2 U hU hUc

/-- The multiple of `Δ` changes only the second charge. -/
theorem val_fst (r : X.K) {U : Set X.V} (hU : IsClopen U) : (X.val r U).1 = (X.val 0 U).1 ∧ (X.val r U).2.1 = (X.val 0 U).2.1 := by
  have h1 : ∀ a, (X.partVal r a (Sigma.mk a ⁻¹' U)).1 = (X.partVal 0 a (Sigma.mk a ⁻¹' U)).1 ∧ (X.partVal r a (Sigma.mk a ⁻¹' U)).2.1 = (X.partVal 0 a (Sigma.mk a ⁻¹' U)).2.1 := fun a => by
    match a with
    | none => exact ⟨rfl, rfl⟩
    | some e =>
      have hc : IsClopen (Subtype.val '' ((X.ce e) ⁻¹' U)) := (X.emb_val e).isClopen_image (hU.preimage (X.emb_ce e).cont)
      change (X.cellVal (X.sideMul e r) (Subtype.val '' ((X.ce e) ⁻¹' U))).1 = (X.cellVal (X.sideMul e 0) (Subtype.val '' ((X.ce e) ⁻¹' U))).1 ∧
        (X.cellVal (X.sideMul e r) (Subtype.val '' ((X.ce e) ⁻¹' U))).2.1 = (X.cellVal (X.sideMul e 0) (Subtype.val '' ((X.ce e) ⁻¹' U))).2.1
      rw [X.cellVal_apply _ hc, X.cellVal_apply (X.sideMul e 0) hc]
      refine ⟨rfl, ?_⟩
      change _ + (X.sideMul e r) • (X.mark _).1 = _ + (X.sideMul e 0) • (X.mark _).1
      rw [mark_fst, smul_zero, smul_zero]
  constructor
  · rw [val, val, Charge.sigma_apply, Charge.sigma_apply, Prod.fst_sum, Prod.fst_sum]
    exact Finset.sum_congr rfl fun a _ => (h1 a).1
  · rw [val, val, Charge.sigma_apply, Charge.sigma_apply, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, Prod.fst_sum]
    exact Finset.sum_congr rfl fun a _ => (h1 a).2

/-! ### The invariant probability -/

/-- **The mass** `ν` on the new vertex space. -/
noncomputable def massV : Charge X.V X.K := (X.val 0).map (AddMonoidHom.fst _ _)

theorem massV_pos {U : Set X.V} (hU : IsClopen U) (hne : U.Nonempty) : 0 < X.massV U := (X.fillsOn_val 0).pos U (subset_univ _) hU hne

theorem univ_nonempty : (univ : Set X.V).Nonempty := ⟨X.up (X.S.kk false (0, X.S.p₀), X.ω₀), mem_univ _⟩

/-- An involution that carries a charge from one side of its domain to the other preserves it. -/
theorem preservesOn_of_half {V G : Type*} [TopologicalSpace V] [AddCommGroup G] {κ : Charge V G} {W A : Set V} {t : V → V} (ht : Continuous t) (hinv : ∀ v, t (t v) = v)
    (hA : IsClopen A) (hW : ∀ v ∈ W, v ∉ A → t v ∈ A) (hWt : ∀ v ∈ W, t v ∈ W) (h : ∀ U ⊆ W ∩ A, IsClopen U → κ (t ⁻¹' U) = κ U) : PreservesOn κ W t := fun U hU hUc => by
  have hsub : t ⁻¹' (U \ A) ⊆ W ∩ A := fun v hv => by
    have h3 : t v ∈ U \ A := hv
    have h4 := hW _ (hU h3.1) h3.2
    have h5 := hWt _ (hU h3.1)
    rw [hinv] at h4 h5
    exact ⟨h5, h4⟩
  have h1 := h (U ∩ A) (inter_subset_inter_left _ hU) (hUc.inter hA)
  have h2 := h (t ⁻¹' (U \ A)) hsub ((hUc.diff hA).preimage ht)
  have h6 : t ⁻¹' (t ⁻¹' (U \ A)) = U \ A := by ext v; change t (t v) ∈ U \ A ↔ v ∈ U \ A; rw [hinv]
  rw [h6] at h2
  rw [← κ.inter_add_diff hUc hA, ← h1, h2, ← κ.union ((hUc.inter hA).preimage ht) ((hUc.diff hA).preimage ht) (disjoint_sdiff_inter.symm.preimage t),
    ← preimage_union, inter_union_sdiff]

/-- **Every edge preserves the mass.** -/
theorem preserves_massV (i : Names p) : PreservesOn X.massV ((X.sys θ).act i) ((X.sys θ).t i) := by
  rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
  · by_cases hi : i = .inr .al
    · subst hi
      have hsw : IsSwap (range (X.S.xx false false)) (range (X.S.xx true true)) (X.J.map .al) := X.J.swap .al
      refine preservesOn_of_half ((X.top_sys θ).cont _) (Sys.t_t _) (X.emb_up.isClopen_image ((X.S.emb_xx false false).isClopen_range.prod isClopen_univ)) ?_
        (fun v hv => Sys.t_mem hv) fun U hU hUc => ?_
      · rintro _ ⟨⟨y, ω⟩, hy, rfl⟩ h
        have hy' : y ∈ range (X.S.xx false false) ∪ range (X.S.xx true true) := hy.1
        rw [show (X.sys θ).t (.inl (.inl (.inr .al))) (X.up (y, ω)) = X.up (X.J.sys.t (.inr .al) y, ω) from X.base_up _ y ω]
        rcases hy' with h' | h'
        · exact absurd ⟨(y, ω), ⟨h', mem_univ _⟩, rfl⟩ h
        · exact ⟨_, ⟨hsw.right y h', mem_univ _⟩, rfl⟩
      · have h1 := congrArg Prod.fst (X.val_al θ (fun v hv => (hU hv).2) hUc)
        refine h1.trans ?_
        change (X.val 0 U).1 - (∑ z, Charge.dirac (X.up (X.S.xx false false (X.S.starPt z), X.ω₀)) ((0 : X.K), X.widen (p.b z)) U).1 = _
        rw [Prod.fst_sum, Finset.sum_eq_zero fun z _ => ?_, sub_zero]; · rfl
        by_cases h : X.up (X.S.xx false false (X.S.starPt z), X.ω₀) ∈ U
        · rw [Charge.dirac_of_mem h]
        · rw [Charge.dirac_of_notMem h]; rfl
    · exact fun U hU hUc => congrArg Prod.fst (X.val_inherited θ hi hU hUc)
  · refine preservesOn_of_half ((X.top_sys θ).cont _) (Sys.t_t _) (X.emb_ce e).isClopen_range ?_ (fun v hv => Sys.t_mem hv) fun U hU hUc => ?_
    · intro v hv h
      rw [act_arm] at hv
      rcases hv with hv | ⟨c, hc, rfl⟩
      · exact absurd hv h
      · exact X.arm_la θ e j c hc
    · exact (congrArg Prod.fst (X.val_arm θ e j (fun v hv => (hU hv).2) hUc)).trans (X.val_fst _ hUc).1

/-- The first charge of a value. -/
noncomputable def muHom : X.Val →+ (p.Fam → X.K) := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)

/-- **The first charge** `μ` on the new vertex space. -/
noncomputable def muV : Charge X.V (p.Fam → X.K) := (X.val 0).map X.muHom

open Classical in
/-- The first charge that an edge misses. -/
noncomputable def missingV (i : Names p) : Charge X.V (p.Fam → X.K) :=
  if i = .inl (.inl (.inr .al)) then Charge.sum fun z => Charge.dirac (X.up (X.S.xx false false (X.S.starPt z), X.ω₀)) (X.widen (p.b z)).1 else 0

/-- **The first charge along the edges**, on side `0`. -/
theorem muV_t (i : Names p) (U : Set X.V) (hU : U ⊆ (X.sys θ).act i ∩ {v | X.sideV v = false}) (hUc : IsClopen U) :
    X.muV ((X.sys θ).t i ⁻¹' U) = X.muV U - X.missingV i U := by
  classical
  rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
  · by_cases hi : i = .inr .al
    · subst hi
      have hUs : U ⊆ X.up '' (range (X.S.xx false false) ×ˢ univ) := fun v hv => by
        obtain ⟨⟨y, ω⟩, hy, rfl⟩ := (hU hv).1
        have hy' : y ∈ range (X.S.xx false false) ∪ range (X.S.xx true true) := hy.1
        rcases hy' with h | ⟨z, rfl⟩
        · exact ⟨_, ⟨h, mem_univ _⟩, rfl⟩
        · exact absurd (hU hv).2 (by change ¬ (true = false); decide)
      have h1 := congrArg X.muHom (X.val_al θ hUs hUc)
      rw [map_sub, map_sum] at h1
      refine h1.trans ?_
      rw [missingV, ite_eq_left rfl, Charge.sum_apply]
      refine congrArg (X.muHom (X.val 0 U) - ·) (Finset.sum_congr rfl fun z _ => ?_)
      by_cases h : X.up (X.S.xx false false (X.S.starPt z), X.ω₀) ∈ U
      · rw [Charge.dirac_of_mem h, Charge.dirac_of_mem h]; rfl
      · rw [Charge.dirac_of_notMem h, Charge.dirac_of_notMem h]; exact map_zero _
    · rw [missingV, ite_eq_right fun h => hi (Sum.inl.inj (Sum.inl.inj h))]
      exact (congrArg (fun v : X.Val => v.2.1) (X.val_inherited θ hi (fun v hv => (hU hv).1) hUc)).trans (sub_zero _).symm
  · have hne : armName e j ≠ (.inl (.inl (.inr .al)) : Names p) := fun h => by
      by_cases hj : j = 0
      · subst hj; rw [armName_zero] at h; cases h
      · rw [show armName e j = .inr (e, ⟨j, hj⟩) from dite_eq_right hj] at h; cases h
    rw [missingV, ite_eq_right hne]
    refine Eq.trans ?_ (sub_zero _).symm
    cases e
    · have h1 : U ⊆ range (X.ce false) := fun v hv => by
        have h2 := (hU hv).1
        rw [act_arm] at h2
        rcases h2 with h2 | ⟨c, -, rfl⟩
        · exact h2
        · exact absurd (hU hv).2 (by rw [mem_ofPred_eq, sideV_la]; decide)
      exact (congrArg (fun v : X.Val => v.2.1) (X.val_arm θ false j h1 hUc)).trans (X.val_fst _ hUc).2
    · have h1 : U ⊆ X.la true '' X.arm true j := fun v hv => by
        have h2 := (hU hv).1
        rw [act_arm] at h2
        rcases h2 with ⟨c, rfl⟩ | h2
        · exact absurd (hU hv).2 (by rw [mem_ofPred_eq, sideV_ce]; decide)
        · exact h2
      have hpre : (X.sys θ).t (armName true j) ⁻¹' U ⊆ range (X.ce true) := fun v hv => by
        obtain ⟨c, hc, h⟩ := h1 hv
        have h3 := X.arm_la θ true j c hc
        rwa [h, Sys.t_t] at h3
      have h4 := congrArg (fun v : X.Val => v.2.1) (X.val_arm θ true j hpre (hUc.preimage ((X.top_sys θ).cont _)))
      rw [show (X.sys θ).t (armName true j) ⁻¹' ((X.sys θ).t (armName true j) ⁻¹' U) = U from by
        ext v; change (X.sys θ).t (armName true j) ((X.sys θ).t (armName true j) v) ∈ U ↔ v ∈ U; rw [Sys.t_t]] at h4
      exact ((X.val_fst (X.shift true j) (hUc.preimage ((X.top_sys θ).cont _))).2.symm.trans h4.symm)

/-- **The first charge of side `0` exceeds that of side `1` by the vector of ones** (Section 13.1). -/
theorem muV_sides : X.muV {v | X.sideV v = false} - X.muV {v | X.sideV v = true} = (X.widen p.one).1 := by
  classical
  have h1 : ∀ s, {v | X.sideV v = s} = X.up '' ({y | X.S.side y = s} ×ˢ univ) ∪ X.ce s '' univ := fun s => by
    ext v
    rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e, c, rfl⟩
    · rw [mem_ofPred_eq, sideV_up]
      constructor
      · exact fun h => Or.inl ⟨(y, ω), ⟨h, mem_univ _⟩, rfl⟩
      · rintro (⟨v, hv, h⟩ | ⟨c, -, h⟩)
        · rw [X.emb_up.inj h] at hv; exact hv.1
        · exact absurd h (X.ce_ne_up s c _)
    · rw [mem_ofPred_eq, sideV_ce]
      constructor
      · rintro rfl; exact Or.inr ⟨c, mem_univ _, rfl⟩
      · rintro (⟨v, -, h⟩ | ⟨c', -, h⟩)
        · exact absurd h.symm (X.ce_ne_up e c v)
        · exact (Option.some.inj (congrArg Sigma.fst h)).symm
  have h2 : ∀ s, X.muV {v | X.sideV v = s} = (X.widen (X.S.κ {y | X.S.side y = s}).2).1 + (X.widen (-(p.d : ℚ) • p.one)).1 := fun s => by
    have hc1 : IsClopen (X.up '' ({y | X.S.side y = s} ×ˢ univ)) := X.emb_up.isClopen_image ((X.S.isClopen_side s).prod isClopen_univ)
    have hc2 : IsClopen (X.ce s '' univ) := (X.emb_ce s).isClopen_image isClopen_univ
    have hdis : Disjoint (X.up '' ({y | X.S.side y = s} ×ˢ univ)) (X.ce s '' univ) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨y, -, rfl⟩ ⟨c, -, h⟩
      exact X.ce_ne_up s c y h
    rw [h1, X.muV.union hc1 hc2 hdis]
    refine congrArg₂ (· + ·) ?_ ?_
    · change (X.val 0 (X.up '' _)).2.1 = _
      rw [val_up, prodVal, X.withCube_rect _ _ (X.S.isClopen_side s), ite_eq_left (mem_univ _), X.N.κ_univ]
      change (X.widen _).1 + 0 + (X.S.κ _).1 • (0 : p.Fam → X.K) = _
      rw [add_zero, smul_zero, add_zero]
    · change (X.val 0 (X.ce s '' univ)).2.1 = _
      rw [val_ce, image_univ, Subtype.range_coe]
      have h3 : X.sideMul s 0 = 0 := by cases s <;> rfl
      rw [h3, total_arm]
      change (X.widen _).1 + 0 = _
      rw [add_zero]
  rw [h2, h2, add_sub_add_right_eq_sub, ← Prod.fst_sub, ← map_sub, ← Prod.snd_sub, X.S.sides]

end Star

end Paper11
