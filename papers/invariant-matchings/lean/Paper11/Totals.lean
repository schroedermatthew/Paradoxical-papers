import Paper11.Space

/-!
# Paper 11: filling pairs and totals (Sections 7.1 and 7.2)

All pairs are filling. We compute the table of Section 7.2, and we compare the two sides: they have the same mass, and the charge of side 0 exceeds the charge of
side 1 by the vector of ones.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- Every nonempty clopen set of marked trees contains a nonempty clopen set without trees with infinite marks. -/
theorem Par.exists_finite_part {p : Par} {i : Bool} {U : Set (p.kind i).H} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsClopen V ∧ V.Nonempty ∧ Disjoint V Kind.zset := by
  have h0 := Par.proposition7_one (p := p) (i := i)
  have h1 : ∃ q ∈ U, q ∉ Kind.zset := by
    by_contra h
    push Not at h
    have h2 := MeasureTheory.measure_mono (μ := p.nu i) h
    rw [h0.2.2.1] at h2
    exact (h0.2.2.2.2 U hU hne).not_ge h2
  obtain ⟨q, hq, hqz⟩ := h1
  obtain ⟨V, hV, hqV, hVU⟩ := exists_isClopen_mem_of_isOpen (hU.2.inter (Kind.isClosed_zset (K := p.kind i)).isOpen_compl) ⟨hq, hqz⟩
  exact ⟨V, fun x hx => (hVU hx).1, hV, ⟨q, hqV⟩, disjoint_left.2 fun x hx => (hVU hx).2⟩

theorem Par.posOn_treeMass {p : Par} {i : Bool} (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra ℚ K] :
    PosOn ((p.treeMass i).map (algebraMap ℚ K).toAddMonoidHom) univ := fun U _ hU hne => by
  have h1 : 0 < p.treeMass i U := Par.treeMass_pos hU hne
  change (0 : K) < algebraMap ℚ K (p.treeMass i U)
  rw [eq_ratCast]
  exact_mod_cast h1

theorem Charge.map_one_mul {X : Type*} [TopologicalSpace X] (κ : Charge X ℚ) : κ.map (AddMonoidHom.mulLeft (1 : ℚ)) = κ := by
  cases κ
  simp only [Charge.map, AddMonoidHom.coe_mulLeft, one_mul]

namespace Frame

variable {p : Par} (S : Frame p)

/-! ### Filling -/

/-- The pair on the old part is filling. -/
theorem fillsOn_oldPair (i : Bool) : FillsOn (S.oldPair i) univ := by
  have h1 := lemma4 (p.posOn_treeMass (i := i) S.B.K) (S.B.fills 0) (one_ne_zero (α := ℚ))
    (κ := Charge.push (f := fun x : (p.kind i).T => (Kind.inf x, S.p₀)) (Kind.continuous_inf.prodMk continuous_const) (start i)) fun U hU hne => by
      obtain ⟨W, V, hW, hV, hWne, hVne, hWV⟩ := exists_rect hU hne
      obtain ⟨W', h1, h2, h3, h4⟩ := Par.exists_finite_part hW hWne
      refine ⟨W', V, h2, hV, h3, hVne, (prod_mono h1 subset_rfl).trans hWV, fun R hR _ => ?_⟩
      have h5 : (fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' R = ∅ :=
        eq_empty_of_forall_notMem fun x hx => disjoint_left.1 h4 (hR hx).1 (Kind.inf_mem x)
      change start i (_ ⁻¹' R) = 0
      rw [h5, Charge.empty]
  rw [Charge.map_one_mul] at h1
  exact h1

theorem fillsOn_xxPair (i : Bool) : FillsOn (S.xxPair i) univ :=
  FillsOn.pull _ (S.emb_incl i).cont _ ((S.fillsOn_oldPair i).mono (subset_univ _))

theorem posOn_quMass (p : Par) (i : Bool) : PosOn (quMass p i) univ := fun _ _ hU hne =>
  Par.baseCharge_pos ((ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image hU) (hne.image _)

theorem fillsOn_ssPair : FillsOn S.ssPair univ := SSpace.fillsOn _ _ _ _ (posOn_quMass p false)

theorem bracket_pos' : (0 : S.B.K) < (bracket p.d : S.B.K) := by exact_mod_cast bracket_pos p.one_le_d

theorem fillsOn_layerPair : FillsOn S.layerPair univ := FillsOn.scale (S.B.fills _) S.bracket_pos'

theorem kkPair_layer (l : Fin (S.L + 1)) (U : Set S.B.P) : S.kkPair (Prod.mk l '' U) = S.layerPair U := by
  classical
  change ∑ l', S.layerPair (Prod.mk l' ⁻¹' (Prod.mk l '' U)) = _
  rw [Finset.sum_eq_single l, preimage_image_eq _ (Prod.mk_right_injective l)]
  · intro l' _ hl
    rw [show Prod.mk l' ⁻¹' (Prod.mk l '' U) = ∅ from eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨y, -, hy⟩ := hx
      exact hl (congrArg Prod.fst hy).symm, Charge.empty]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem fillsOn_kkPair : FillsOn S.kkPair univ := by
  have h1 : (univ : Set (Fin (S.L + 1) × S.B.P)) = ⋃ l, Prod.mk l '' univ := by
    ext ⟨l, x⟩
    simp
  have h2 : ∀ l : Fin (S.L + 1), ClopenEmb (Prod.mk l : S.B.P → Fin (S.L + 1) × S.B.P) := fun l => ClopenEmb.prodMk l
  rw [h1]
  refine FillsOn.iUnion (fun l => (h2 l).isClopen_image isClopen_univ) (fun l l' hl => disjoint_left.2 ?_) fun l => ?_
  · rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    exact hl (congrArg Prod.fst hy).symm
  · refine FillsOn.image (h2 l).inj (h2 l).cont (fun U hU => (h2 l).isClopen_image hU) ?_
    exact S.fillsOn_layerPair.congr fun U _ _ => S.kkPair_layer l U

theorem fillsOn_pieces : ∀ a, FillsOn (S.pieces a) univ
  | .old i => S.fillsOn_oldPair i
  | .xx i _ => S.fillsOn_xxPair i
  | .ss _ => S.fillsOn_ssPair
  | .kk _ => S.fillsOn_kkPair

/-- **All pairs are filling.** -/
theorem fillsOn : FillsOn S.κ univ := by
  have h1 : (univ : Set S.Y) = ⋃ a, Sigma.mk a '' univ := by
    ext ⟨a, x⟩
    simp
  have h2 : ∀ a, ClopenEmb (Sigma.mk a : S.Car a → S.Y) := fun a => ClopenEmb.sigmaMk (A := S.Car) a
  rw [h1]
  refine FillsOn.iUnion (fun a => (h2 a).isClopen_image isClopen_univ) (fun a a' ha => disjoint_left.2 ?_) fun a => (S.fillsOn_pieces a).sigma
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
  exact ha (congrArg Sigma.fst hy).symm

/-! ### Invariance under the old edges -/

/-- The old edges act on the first coordinate. -/
theorem oldPair_turn (i : Bool) (c : (p.kind i).Col) {U : Set ((p.kind i).H × S.B.P)} (hU : IsClopen U) :
    S.oldPair i (Prod.map (Kind.turnFun c) id ⁻¹' U) = S.oldPair i U := by
  have h1 : S.oldMass i (Prod.map (Kind.turnFun c) id ⁻¹' U) = S.oldMass i U :=
    Charge.prod_preimage _ (Kind.continuous_turnFun c) continuous_id
      (fun V hV => congrArg (algebraMap ℚ S.B.K) (Par.treeMass_turn c hV)) (fun _ _ => rfl) hU
  have h2 : chargeProd (p.treeMass i) (S.B.μ 0) (Prod.map (Kind.turnFun c) id ⁻¹' U) = chargeProd (p.treeMass i) (S.B.μ 0) U :=
    Charge.prod_preimage _ (Kind.continuous_turnFun c) continuous_id (fun V hV => Par.treeMass_turn c hV) (fun _ _ => rfl) hU
  have h3 : start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (Prod.map (Kind.turnFun c) id ⁻¹' U)) =
      start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' U) := by
    have h4 : IsClopen ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' U) := hU.preimage (Kind.continuous_inf.prodMk continuous_const)
    have h5 : (fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' (Prod.map (Kind.turnFun c) id ⁻¹' U) =
        (p.spec i).fullTurn c ⁻¹' ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' U) := by
      ext x
      change (Kind.turnFun c (Kind.inf x), S.p₀) ∈ U ↔ (Kind.inf ((p.spec i).fullTurn c x), S.p₀) ∈ U
      rw [Kind.turnFun_inf]
    rw [h5]
    cases i
    · exact Par.init_turn c h4
    · rfl
  exact Prod.ext h1 (congrArg₂ (· + ·) h3 h2)

/-! ### The table of Section 7.2 -/

/-- The charge of a cell: `b_z` for `i = 0` and `c = c_*`, and zero otherwise. -/
noncomputable def cellCharge (p : Par) (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : p.Fam → ℚ := if i = false ∧ c = cStar p.d then p.b z else 0

theorem start_cell (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : start i (p.cell i c z) = cellCharge p i c z := by
  cases i
  · change p.init _ = _
    rw [Par.init_cell, cellCharge]
    simp
  · simp only [cellCharge, Bool.true_eq_false, false_and, ite_false]
    rfl

/-- The pair of a set of old trees that is given by the unmarked trees. -/
theorem oldPair_forget (i : Bool) {V : Set (p.kind i).T} (hV : IsClopen V) :
    S.oldPair i ((Kind.forget ⁻¹' V) ×ˢ univ) = ((p.baseCharge i V : S.B.K), start i V) := by
  have hV' : IsClopen (Kind.forget ⁻¹' V : Set (p.kind i).H) := hV.preimage Kind.continuous_forget
  refine Prod.ext ?_ ?_
  · change massProd _ _ _ = _
    rw [massProd_rect _ _ hV', S.B.ν_univ, mul_one, Par.treeMass_forget hV, eq_ratCast]
  · change start i ((fun x : (p.kind i).T => (Kind.inf x, S.p₀)) ⁻¹' ((Kind.forget ⁻¹' V) ×ˢ univ)) + chargeProd _ _ _ = _
    rw [chargeProd_rect _ _ hV', S.B.μ_univ, smul_zero, add_zero]
    congr 1
    ext x
    simp [Kind.forget_inf]

/-- The copy of a cell in `R` and `J`. -/
def xxCell (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : Set (p.Th i × S.B.P) := {x | Kind.forget x.1.1 ∈ p.cell i c z}

theorem isClopen_xxCell (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) : IsClopen (S.xxCell i c z) :=
  (Par.isClopen_cell c z).preimage (Kind.continuous_forget.comp (continuous_subtypeVal.comp continuous_fst))

theorem incl_image (i : Bool) {V : Set (p.kind i).T} (hV : V ⊆ (p.kind i).terminals) :
    S.incl i '' {x | Kind.forget x.1.1 ∈ V} = (Kind.forget ⁻¹' V) ×ˢ univ := by
  ext ⟨q, x⟩
  constructor
  · rintro ⟨⟨q', x'⟩, h, e⟩
    obtain rfl : q'.1 = q := congrArg Prod.fst e
    exact ⟨h, mem_univ _⟩
  · rintro ⟨h, -⟩
    exact ⟨(⟨q, hV h⟩, x), h, rfl⟩

/-- **The table**, first two rows: `Θ_i(c,z)` and its copies in `R` and `J`. -/
theorem total_xx (i : Bool) (c : Fin (p.d + 1)) (z : GBox p.g) :
    S.oldPair i (p.theta i c z ×ˢ univ) = (((p.d * p.prop c z : ℚ) : S.B.K), cellCharge p i c z) ∧
      S.xxPair i (S.xxCell i c z) = (((p.d * p.prop c z : ℚ) : S.B.K), cellCharge p i c z) := by
  have h1 := S.oldPair_forget i (Par.isClopen_cell (p := p) c z)
  rw [Par.baseCharge_cell, start_cell] at h1
  refine ⟨h1, ?_⟩
  change S.oldPair i (S.incl i '' S.xxCell i c z) = _
  rw [xxCell, incl_image _ _ (Par.cell_subset c z)]
  exact h1

/-- The part `A_e(c,z)` of the space `S`. -/
def ssCell (e : Fin 3) (c : Fin (p.d + 1)) (z : GBox p.g) : Set (SSpace S.B (p.Qu false)) := SSpace.part S.B e (Subtype.val ⁻¹' p.cell false c z)

theorem isClopen_ssCell (e : Fin 3) (c : Fin (p.d + 1)) (z : GBox p.g) : IsClopen (S.ssCell e c z) :=
  SSpace.isClopen_part e ((Par.isClopen_cell c z).preimage continuous_subtypeVal)

theorem image_quot (i : Bool) {V : Set (p.kind i).T} (hV : V ⊆ (p.kind i).terminals) :
    (Subtype.val '' (Subtype.val ⁻¹' V : Set (p.Qu i)) : Set (p.kind i).T) = V := by
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  exact inter_eq_left.2 hV

theorem ν_A_zero' : p.weights.ν (D.A 0) = 1 := p.weights.ν_A_zero
theorem ν_A_one' : p.weights.ν (D.A 1) = 1 := p.weights.ν_A_one
theorem ν_A_two' : p.weights.ν (D.A 2) * p.d = bracket p.d := by
  have hd : (p.d : ℚ) ≠ 0 := by have := p.one_le_d; positivity
  rw [p.weights.ν_A_two]
  change (2 * ((bracket p.d / 2 + p.d) / p.d) - 2 * 1) * (p.d : ℚ) = _
  field_simp
  ring

/-- The pair of the points over `A_e` with a coordinate in `V`. -/
theorem ssPair_part (e : Fin 3) {V : Set (p.kind false).T} (hV : IsClopen V) (hVt : V ⊆ (p.kind false).terminals) :
    S.ssPair (SSpace.part S.B e (Subtype.val ⁻¹' V)) =
      ((((p.weights.ν (D.A e) * p.baseCharge false V : ℚ) : S.B.K)), if e = 0 then p.init V else if e = 1 then 0 else -p.init V) := by
  have h1 : IsClopen (Subtype.val ⁻¹' V : Set (p.Qu false)) := hV.preimage continuous_subtypeVal
  have h2 : quMass p false (Subtype.val ⁻¹' V) = p.baseCharge false V := congrArg (p.baseCharge false) (image_quot false hVt)
  have h3 : quInit p (Subtype.val ⁻¹' V) = p.init V := congrArg p.init (image_quot false hVt)
  refine Prod.ext ?_ ?_
  · change SSpace.mass _ _ _ _ = _
    rw [SSpace.mass_part _ _ _ h1, h2, eq_ratCast]
  · change SSpace.charge _ _ _ _ _ = _
    rw [SSpace.charge_part _ _ _ _ _ h1, h3]

/-- **The table**, the rows for `A_0(c,z)`, `A_1(c,z)` and `A_2(c,z)`. -/
theorem total_ss (c : Fin (p.d + 1)) (z : GBox p.g) :
    S.ssPair (S.ssCell 0 c z) = (((p.d * p.prop c z : ℚ) : S.B.K), cellCharge p false c z) ∧
    S.ssPair (S.ssCell 1 c z) = (((p.d * p.prop c z : ℚ) : S.B.K), 0) ∧
    S.ssPair (S.ssCell 2 c z) = (((p.prop c z * bracket p.d : ℚ) : S.B.K), -cellCharge p false c z) := by
  have h0 : p.init (p.cell false c z) = cellCharge p false c z := start_cell false c z
  refine ⟨?_, ?_, ?_⟩
  · rw [ssCell, ssPair_part _ _ (Par.isClopen_cell c z) (Par.cell_subset c z), Par.baseCharge_cell, h0, ν_A_zero', one_mul]
    rfl
  · rw [ssCell, ssPair_part _ _ (Par.isClopen_cell c z) (Par.cell_subset c z), Par.baseCharge_cell, h0, ν_A_one', one_mul]
    rfl
  · rw [ssCell, ssPair_part _ _ (Par.isClopen_cell c z) (Par.cell_subset c z), Par.baseCharge_cell, h0, ← mul_assoc, ν_A_two', mul_comm]
    rfl

/-- **The table**, the last row: each layer. -/
theorem total_layer : S.layerPair univ = ((bracket p.d : S.B.K), -(p.d : ℚ) • p.one) := by
  refine Prod.ext ?_ (S.B.μ_univ _)
  change (bracket p.d : S.B.K) * S.B.ν univ = _
  rw [S.B.ν_univ, mul_one]

/-! ### The sums over the cells -/

theorem preimage_terminals (i : Bool) : (Subtype.val ⁻¹' (p.kind i).terminals : Set (p.Qu i)) = univ := eq_univ_of_forall fun x => x.2

/-- The total of a copy of the terminals. -/
theorem total_xx_all (i : Bool) : S.xxPair i univ = ((p.d : S.B.K), if i = false then (p.d : ℚ) • p.one else 0) := by
  change S.oldPair i (S.incl i '' univ) = _
  have h1 : S.incl i '' univ = (Kind.forget ⁻¹' (p.kind i).terminals) ×ˢ univ := by
    rw [← incl_image S i subset_rfl]
    congr 1
    exact (eq_univ_of_forall fun x => x.1.2).symm
  rw [h1, oldPair_forget _ _ Kind.isClopen_terminals, Par.baseCharge_terminals]
  refine Prod.ext (by simp) ?_
  cases i
  · exact Par.init_terminals
  · rfl

/-- The totals of the parts over `A_0`, `A_1` and `A_2`. -/
theorem total_ss_all : S.ssPair (SSpace.over S.B (p.Qu false) 0) = ((p.d : S.B.K), (p.d : ℚ) • p.one) ∧
    S.ssPair (SSpace.over S.B (p.Qu false) 1) = ((p.d : S.B.K), 0) ∧
    S.ssPair (SSpace.over S.B (p.Qu false) 2) = ((bracket p.d : S.B.K), -(p.d : ℚ) • p.one) := by
  have h1 : ∀ e, SSpace.over S.B (p.Qu false) e = SSpace.part S.B e (Subtype.val ⁻¹' (p.kind false).terminals) := fun e => by
    rw [preimage_terminals]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, ssPair_part _ _ Kind.isClopen_terminals subset_rfl, Par.baseCharge_terminals, Par.init_terminals, ν_A_zero', one_mul]
    exact Prod.ext (by simp) rfl
  · rw [h1, ssPair_part _ _ Kind.isClopen_terminals subset_rfl, Par.baseCharge_terminals, ν_A_one', one_mul]
    exact Prod.ext (by simp) rfl
  · rw [h1, ssPair_part _ _ Kind.isClopen_terminals subset_rfl, Par.baseCharge_terminals, Par.init_terminals, ν_A_two']
    exact Prod.ext rfl (neg_smul _ _).symm

/-- The total of the space `S`. -/
theorem total_ssPair : S.ssPair univ = (((2 * p.d + bracket p.d : ℚ) : S.B.K), 0) := by
  have h1 : (univ : Set (SSpace S.B (p.Qu false))) = ⋃ e, SSpace.over S.B (p.Qu false) e := by
    ext x
    simp only [mem_univ, mem_iUnion, SSpace.mem_over, true_iff]
    exact ⟨D.kind x.1.1, rfl⟩
  rw [h1, S.ssPair.iUnion _ (fun e => SSpace.isClopen_over e) fun e e' h => disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 (Weights.A_disjoint h) (SSpace.mem_over.1 hx) (SSpace.mem_over.1 hx'), Fin.sum_univ_three, S.total_ss_all.1, S.total_ss_all.2.1,
    S.total_ss_all.2.2]
  refine Prod.ext ?_ ?_
  · change (p.d : S.B.K) + p.d + bracket p.d = _
    push_cast; ring
  · change (p.d : ℚ) • p.one + 0 + -(p.d : ℚ) • p.one = 0
    rw [neg_smul, add_zero, add_neg_cancel]

/-! ### The two sides -/

/-- The side of a vertex. -/
def side : S.Y → Bool
  | ⟨.old _, x⟩ => Par.treeSide (Kind.forget x.1)
  | ⟨.xx _ s, _⟩ => s
  | ⟨.ss s, _⟩ => s
  | ⟨.kk s, _⟩ => s

theorem isClopen_side (s : Bool) : IsClopen {y | S.side y = s} := by
  have h : ∀ a, IsClopen (Sigma.mk a ⁻¹' {y : S.Y | S.side y = s}) := fun a => ?_
  · exact ⟨isClosed_sigma_iff.2 fun a => (h a).1, isOpen_sigma_iff.2 fun a => (h a).2⟩
  match a with
  | .old i => exact (Par.isClopen_treeSide s).preimage (Kind.continuous_forget.comp continuous_fst)
  | .xx i s' => exact ⟨isClosed_const (p := s' = s), isOpen_const (p := s' = s)⟩
  | .ss s' => exact ⟨isClosed_const (p := s' = s), isOpen_const (p := s' = s)⟩
  | .kk s' => exact ⟨isClosed_const (p := s' = s), isOpen_const (p := s' = s)⟩

theorem sum_pc {G : Type*} [AddCommGroup G] (f : Pc → G) : ∑ a, f a = (f (.old false) + f (.old true)) +
    ((f (.xx false false) + f (.xx false true)) + (f (.xx true false) + f (.xx true true))) + (f (.ss false) + f (.ss true)) +
      (f (.kk false) + f (.kk true)) := by
  have h : (Finset.univ : Finset Pc) = {.old false, .old true, .xx false false, .xx false true, .xx true false, .xx true true, .ss false, .ss true,
    .kk false, .kk true} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

/-- The two sides of the old parts. -/
theorem old_sides (i s : Bool) : S.oldPair i {x | Par.treeSide (Kind.forget x.1) = s} =
    ((p.baseCharge i {x | Par.treeSide x = s} : S.B.K), start i {x | Par.treeSide x = s}) := by
  rw [← S.oldPair_forget i (Par.isClopen_treeSide s)]
  congr 1
  ext x
  simp

/-- The difference of the two sides on one piece. -/
noncomputable def sideDiff (a : Pc) : S.Val := S.pieces a (Sigma.mk a ⁻¹' {y | S.side y = false}) - S.pieces a (Sigma.mk a ⁻¹' {y | S.side y = true})

theorem sideDiff_false {a : Pc} (h : ∀ x, S.side ⟨a, x⟩ = false) : S.sideDiff a = S.pieces a univ := by
  have h1 : (Sigma.mk a ⁻¹' {y | S.side y = false} : Set (S.Car a)) = univ := eq_univ_of_forall h
  have h2 : (Sigma.mk a ⁻¹' {y | S.side y = true} : Set (S.Car a)) = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h3 : S.side ⟨a, x⟩ = true := hx
    rw [h x] at h3
    exact Bool.noConfusion h3
  rw [sideDiff, h1, h2, Charge.empty, sub_zero]

theorem sideDiff_true {a : Pc} (h : ∀ x, S.side ⟨a, x⟩ = true) : S.sideDiff a = -S.pieces a univ := by
  have h1 : (Sigma.mk a ⁻¹' {y | S.side y = true} : Set (S.Car a)) = univ := eq_univ_of_forall h
  have h2 : (Sigma.mk a ⁻¹' {y | S.side y = false} : Set (S.Car a)) = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h3 : S.side ⟨a, x⟩ = false := hx
    rw [h x] at h3
    exact Bool.noConfusion h3
  rw [sideDiff, h1, h2, Charge.empty, zero_sub]

theorem sideDiff_old_false : S.sideDiff (Pc.old false) = (1, p.one) := by
  change S.oldPair false {x | Par.treeSide (Kind.forget x.1) = false} - S.oldPair false {x | Par.treeSide (Kind.forget x.1) = true} = _
  rw [old_sides, old_sides]
  refine Prod.ext ?_ (Par.init_side (p := p))
  change ((_ : ℚ) : S.B.K) - ((_ : ℚ) : S.B.K) = 1
  rw [← Rat.cast_sub, show p.baseCharge false {x | Par.treeSide x = false} - p.baseCharge false {x | Par.treeSide x = true} = 1 from Par.baseCharge_side,
    Rat.cast_one]

theorem sideDiff_old_true : S.sideDiff (Pc.old true) = (-1, 0) := by
  change S.oldPair true {x | Par.treeSide (Kind.forget x.1) = false} - S.oldPair true {x | Par.treeSide (Kind.forget x.1) = true} = _
  rw [old_sides, old_sides]
  refine Prod.ext ?_ (sub_self (0 : p.Fam → ℚ))
  change ((_ : ℚ) : S.B.K) - ((_ : ℚ) : S.B.K) = -1
  have h : p.baseCharge true {x | Par.treeSide x = true} - p.baseCharge true {x | Par.treeSide x = false} = 1 := Par.baseCharge_side
  rw [← Rat.cast_sub, ← neg_sub, h, Rat.cast_neg, Rat.cast_one]

/-- **The two sides have the same mass, and the charge of side 0 exceeds that of side 1 by the vector of ones.** -/
theorem sides : S.κ {y | S.side y = false} - S.κ {y | S.side y = true} = (0, p.one) := by
  have h1 : S.κ {y | S.side y = false} - S.κ {y | S.side y = true} = ∑ a, S.sideDiff a := (Finset.sum_sub_distrib _ _).symm
  rw [h1, sum_pc, sideDiff_old_false, sideDiff_old_true, S.sideDiff_false (a := Pc.xx false false) fun _ => rfl,
    S.sideDiff_true (a := Pc.xx false true) fun _ => rfl, S.sideDiff_false (a := Pc.xx true false) fun _ => rfl,
    S.sideDiff_true (a := Pc.xx true true) fun _ => rfl, S.sideDiff_false (a := Pc.ss false) fun _ => rfl,
    S.sideDiff_true (a := Pc.ss true) fun _ => rfl, S.sideDiff_false (a := Pc.kk false) fun _ => rfl,
    S.sideDiff_true (a := Pc.kk true) fun _ => rfl]
  have h2 : S.pieces (Pc.xx false false) univ + -S.pieces (Pc.xx false true) univ = 0 := add_neg_cancel (S.xxPair false univ)
  have h3 : S.pieces (Pc.xx true false) univ + -S.pieces (Pc.xx true true) univ = 0 := add_neg_cancel (S.xxPair true univ)
  have h4 : S.pieces (Pc.ss false) univ + -S.pieces (Pc.ss true) univ = 0 := add_neg_cancel (S.ssPair univ)
  have h5 : S.pieces (Pc.kk false) univ + -S.pieces (Pc.kk true) univ = 0 := add_neg_cancel (S.kkPair univ)
  rw [h2, h3, h4, h5, add_zero, add_zero, add_zero, add_zero]
  exact Prod.ext (add_neg_cancel 1) (add_zero _)

end Frame

end Paper11
