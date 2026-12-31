import Paper11.LemmaFour
import Paper11.Star

/-!
# Paper 11: the vertex space with the centers (Sections 9.2, 9.3 and 10.1)

The new vertex space consists of the product `Y' × Z` and of two spaces of centers. The centers on side `0` are a copy of `V_1` and the centers on side `1` are a copy of `W_1`. The arm
`j` of a center on side `e` ends in the layers on the other side. Arms and layers are numbered from `0`.
-/

namespace Paper11

open Set Function Topology Paper3 PartialForests BlockTreeSpec Charges

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

instance : CompactSpace X.F := isCompact_iff_compactSpace.1 X.F_closed.isCompact

include X in
/-- The number `n` of the first arms is smaller than the degree. -/
theorem n_lt : n < p.d := by
  have h1 := X.hd; have h2 := X.hq; have h3 := X.hn
  rw [h1]
  calc n = 1 * n := (one_mul n).symm
    _ < q * n := Nat.mul_lt_mul_of_pos_right h2 h3

/-- The points of the layers with the new coordinate. -/
abbrev Cell := (Fin (X.S.L + 1) × X.S.B.P) × Cube

/-- The index of a point of the extra layers: for the arms at side `0` the index of the partition into the sets `V_j`, and for the arms at side `1` the number of the layer. -/
def ix (e : Bool) (c : X.Cell) : Fin p.d := if e then X.num c.1.1 else X.idx (c.2 0) c.1

/-- The set at which the arm `j` ends: `V_j` for the centers on side `0` and `W_j` for the centers on side `1`. -/
def arm (e : Bool) (j : Fin p.d) : Set X.Cell := {c | c.1.1 ≠ 0 ∧ X.ix e c = j}

theorem ix_lc (e : Bool) : IsLocallyConstant (X.ix e) := by
  cases e
  · have h1 : IsLocallyConstant fun c : X.Cell => ((X.idx true c.1, X.idx false c.1), c.2 0) :=
      (((X.idx_lc true).prodMk (X.idx_lc false)).comp_continuous continuous_fst).prodMk
        ((IsLocallyConstant.iff_continuous _).2 ((continuous_apply 0).comp continuous_snd))
    have h2 := h1.comp fun v : (Fin p.d × Fin p.d) × Bool => if v.2 then v.1.1 else v.1.2
    refine (congrArg IsLocallyConstant (funext fun c => ?_)).mp h2
    change (if c.2 0 then X.idx true c.1 else X.idx false c.1) = X.idx (c.2 0) c.1
    cases c.2 0 <;> rfl
  · exact ((IsLocallyConstant.iff_continuous _).2 (continuous_fst.comp continuous_fst)).comp X.num

theorem isClopen_outer : IsClopen {c : X.Cell | c.1.1 ≠ 0} := (isClopen_discrete {(0 : Fin (X.S.L + 1))}ᶜ).preimage (continuous_fst.comp continuous_fst)

theorem isClopen_arm (e : Bool) (j : Fin p.d) : IsClopen (X.arm e j) := X.isClopen_outer.inter ((X.ix_lc e).isClopen_fiber j)

theorem arm_disjoint (e : Bool) : Pairwise (Disjoint on X.arm e) := fun _ _ h => disjoint_left.2 fun _ hc hc' => h (hc.2.symm.trans hc'.2)

/-- The centers on side `e`. -/
abbrev Ctr (e : Bool) := {c : X.Cell // c ∈ X.arm e 0}

/-- The parts of the new vertex space. -/
def CarV : Option Bool → Type
  | none => X.S.Y × Cube
  | some e => X.Ctr e

instance : ∀ a, TopologicalSpace (X.CarV a)
  | none => inferInstanceAs (TopologicalSpace (X.S.Y × Cube))
  | some e => inferInstanceAs (TopologicalSpace (X.Ctr e))

instance (e : Bool) : CompactSpace (X.Ctr e) := isCompact_iff_compactSpace.1 (X.isClopen_arm e 0).1.isCompact
instance (e : Bool) : SecondCountableTopology (X.Ctr e) := TreeSpec.subtype_secondCountable _

instance : ∀ a, CompactSpace (X.CarV a)
  | none => inferInstanceAs (CompactSpace (X.S.Y × Cube))
  | some e => inferInstanceAs (CompactSpace (X.Ctr e))

instance : ∀ a, T2Space (X.CarV a)
  | none => inferInstanceAs (T2Space (X.S.Y × Cube))
  | some e => inferInstanceAs (T2Space (X.Ctr e))

instance : ∀ a, SecondCountableTopology (X.CarV a)
  | none => inferInstanceAs (SecondCountableTopology (X.S.Y × Cube))
  | some e => inferInstanceAs (SecondCountableTopology (X.Ctr e))

instance : ∀ a, TotallyDisconnectedSpace (X.CarV a)
  | none => inferInstanceAs (TotallyDisconnectedSpace (X.S.Y × Cube))
  | some e => inferInstanceAs (TotallyDisconnectedSpace (X.Ctr e))

/-- **The new vertex space.** -/
abbrev V := Σ a : Option Bool, X.CarV a

/-- The product part. -/
def up : X.S.Y × Cube → X.V := fun y => ⟨none, y⟩
/-- The centers. -/
def ce (e : Bool) : X.Ctr e → X.V := fun c => ⟨some e, c⟩
/-- The layers at which the arms of the centers on side `e` end. -/
def la (e : Bool) : X.Cell → X.V := fun c => X.up (X.S.kk (!e) c.1, c.2)

theorem emb_up : ClopenEmb X.up := ClopenEmb.sigmaMk (A := X.CarV) none
theorem emb_ce (e : Bool) : ClopenEmb (X.ce e) := ClopenEmb.sigmaMk (A := X.CarV) (some e)
theorem emb_kk' (s : Bool) : ClopenEmb (Prod.map (X.S.kk s) (id : Cube → Cube)) := (X.S.emb_kk s).prodMap_id
theorem emb_la (e : Bool) : ClopenEmb (X.la e) := X.emb_up.comp (X.emb_kk' (!e))
theorem emb_val (e : Bool) : ClopenEmb (Subtype.val : X.Ctr e → X.Cell) := ClopenEmb.subtypeVal (X.isClopen_arm e 0)

theorem cases_V (v : X.V) : (∃ y, v = X.up y) ∨ ∃ e c, v = X.ce e c := by
  obtain ⟨_ | e, v⟩ := v
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨e, v, rfl⟩

theorem ce_ne_up (e : Bool) (c : X.Ctr e) (y : X.S.Y × Cube) : X.ce e c ≠ X.up y := fun h => by cases congrArg Sigma.fst h

/-! ### The charges (formula (8)) -/

/-- The field of the masses. -/
abbrev K := X.S.B.K
/-- The values of the three charges. -/
abbrev Val := X.K × Charges X.K p.Fam X.F

/-- The first charge group becomes a part of the larger one. -/
noncomputable def widen : (p.Fam → ℚ) →+ Charges X.K p.Fam X.F where
  toFun u := (fun τ => ((u τ : ℚ) : X.K), 0)
  map_zero' := Prod.ext (funext fun _ => Rat.cast_zero) rfl
  map_add' _ _ := Prod.ext (funext fun _ => Rat.cast_add _ _) (add_zero _).symm

/-- The mass on the new coordinate. -/
noncomputable def ρc : Charge Cube X.K := X.N.κ.map (AddMonoidHom.fst _ _)
/-- The two charges on the new coordinate. -/
noncomputable def γc : Charge Cube (Charges X.K p.Fam X.F) := X.N.κ.map (AddMonoidHom.snd _ _)

section Product

variable {W : Type} [TopologicalSpace W] [CompactSpace W]

/-- The product of a pair on a space with the new coordinate: the mass is the product mass, the first charge is evaluated at the point `ϖ_*`, and the mass is multiplied with the
charges on the new coordinate. An additional charge `Δ` is allowed. -/
noncomputable def withCube (κ : Charge W X.S.Val) (Δ : Charge (W × Cube) (Charges X.K p.Fam X.F)) : Charge (W × Cube) X.Val :=
  (massProd (κ.map (AddMonoidHom.fst _ _)) X.ρc).pair
    (((κ.map (X.widen.comp (AddMonoidHom.snd _ _))).push (f := fun w => (w, X.ω₀)) (continuous_id.prodMk continuous_const) + Δ) +
      chargeProd (κ.map (AddMonoidHom.fst _ _)) X.γc)

open Classical in
theorem withCube_rect (κ : Charge W X.S.Val) (Δ : Charge (W × Cube) (Charges X.K p.Fam X.F)) {A : Set W} (hA : IsClopen A) (C : Set Cube) :
    X.withCube κ Δ (A ×ˢ C) = ((κ A).1 * X.N.ρ C, ((if X.ω₀ ∈ C then X.widen (κ A).2 else 0) + Δ (A ×ˢ C)) + (κ A).1 • (X.N.κ C).2) := by
  refine Prod.ext ?_ ?_
  · exact massProd_rect _ _ hA C
  · change (X.widen (κ ((fun w => (w, X.ω₀)) ⁻¹' (A ×ˢ C))).2 + Δ (A ×ˢ C)) + chargeProd _ _ (A ×ˢ C) = _
    rw [chargeProd_rect _ _ hA C]
    congr 2
    by_cases h : X.ω₀ ∈ C
    · rw [ite_eq_left h, show (fun w => (w, X.ω₀)) ⁻¹' (A ×ˢ C) = A from by ext w; simp [h]]
    · rw [ite_eq_right h, show (fun w => (w, X.ω₀)) ⁻¹' (A ×ˢ C) = ∅ from by ext w; simp [h], Charge.empty]; exact map_zero _

/-- Each nonempty open set of binary sequences has a nonempty clopen part that avoids a given point. -/
theorem exists_avoid_point {C : Set Cube} (hC : IsOpen C) (hne : C.Nonempty) (ω₀ : Cube) : ∃ C' ⊆ C, IsClopen C' ∧ C'.Nonempty ∧ ω₀ ∉ C' := by
  obtain ⟨ω, hω⟩ := hne
  have h1 : ∃ ω' ∈ C, ω' ≠ ω₀ := by
    by_cases h : ω = ω₀
    · obtain ⟨C₁, hC₁, hωC₁, hsub⟩ := exists_isClopen_mem_of_isOpen hC hω
      obtain ⟨m, hm⟩ := Word.exists_resolves hC₁
      refine ⟨update ω m (!ω m), hsub ((hm ω _ (Word.pre_congr m fun i hi => (update_of_ne hi.ne _ _).symm)).1 hωC₁), fun h' => ?_⟩
      have h2 := congrFun h' m
      rw [update_self, ← h] at h2
      cases hb : ω m <;> rw [hb] at h2 <;> cases h2
    · exact ⟨ω, hω, h⟩
  obtain ⟨ω', hω', hne'⟩ := h1
  obtain ⟨C', hC', h2, h3⟩ := exists_isClopen_mem_of_isOpen (hC.inter isOpen_compl_singleton) (show ω' ∈ C ∩ {ω₀}ᶜ from ⟨hω', hne'⟩)
  exact ⟨C', fun x hx => (h3 hx).1, hC', ⟨ω', h2⟩, fun h => (h3 h).2 rfl⟩

/-- **Lemma 15 (filling)**, for the products with the new coordinate. The additional charge may be any charge that vanishes on the parts of a rectangle in each nonempty clopen set. -/
theorem fillsOn_withCube [T2Space W] [TotallyDisconnectedSpace W] {κ : Charge W X.S.Val} (hκ : ∀ U, IsClopen U → U.Nonempty → 0 < (κ U).1) {Δ : Charge (W × Cube) (Charges X.K p.Fam X.F)}
    (hΔ : ∀ A C, IsClopen A → A.Nonempty → IsClopen C → C.Nonempty → ∃ A' ⊆ A, IsClopen A' ∧ A'.Nonempty ∧ ∀ U ⊆ A' ×ˢ C, IsClopen U → Δ U = 0) :
    FillsOn (X.withCube κ Δ) univ := by
  have h1 : PosOn ((κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ))).map (algebraMap X.K X.K).toAddMonoidHom) univ := fun U _ hU hne => hκ U hU hne
  have h2 : FillsOn (X.ρc.pair X.γc) univ := X.N.fills
  have h3 := lemma4 (k := X.K) (F := X.K) h1 h2 (one_ne_zero (α := X.K))
    (κ := (κ.map (X.widen.comp (AddMonoidHom.snd _ _))).push (f := fun w => (w, X.ω₀)) (continuous_id.prodMk continuous_const) + Δ) ?_
  · refine h3.congr fun U _ _ => Prod.ext rfl ?_
    change _ = _ + chargeProd ((κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ))).map (AddMonoidHom.mulLeft 1)) X.γc U
    have h4 : (κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ))).map (AddMonoidHom.mulLeft 1) = κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ)) := by
      have h5 : ∀ V, ((κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ))).map (AddMonoidHom.mulLeft 1)) V = κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ)) V := fun V => one_mul _
      cases h6 : κ.map (AddMonoidHom.fst X.K (p.Fam → ℚ)) with
      | mk f hf =>
        rw [h6] at h5
        change (⟨fun V => (1 : X.K) * f V, _⟩ : Charge W X.K) = _
        congr 1
        exact funext fun V => one_mul _
    rw [h4]; rfl
  · intro U hU hne
    obtain ⟨⟨w, ω⟩, hw⟩ := hne
    obtain ⟨A, C, hA, hC, hwA, hωC, hAC⟩ : ∃ A C, IsClopen A ∧ IsClopen C ∧ w ∈ A ∧ ω ∈ C ∧ A ×ˢ C ⊆ U := by
      obtain ⟨m, P, Q, hP, -, hQ, -, -, -, hUe⟩ := exists_rectangles hU
      rw [hUe] at hw
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact ⟨P i, Q i, hP i, hQ i, hi.1, hi.2, by rw [hUe]; exact subset_iUnion (fun i => P i ×ˢ Q i) i⟩
    obtain ⟨C', hC'C, hC', hC'ne, hω₀⟩ := exists_avoid_point hC.2 ⟨ω, hωC⟩ X.ω₀
    obtain ⟨A', hA'A, hA', hA'ne, hv⟩ := hΔ A C' hA ⟨w, hwA⟩ hC' hC'ne
    refine ⟨A', C', hA', hC', hA'ne, hC'ne, (prod_mono hA'A hC'C).trans hAC, fun U' hU' hU'c => ?_⟩
    change X.widen (κ ((fun w => (w, X.ω₀)) ⁻¹' U')).2 + Δ U' = 0
    have h4 : (fun w : W => (w, X.ω₀)) ⁻¹' U' = ∅ := eq_empty_of_forall_notMem fun w' hw' => hω₀ (hU' hw').2
    rw [h4, Charge.empty, hv U' hU' hU'c, add_zero]; exact map_zero _

end Product

end Star

end Paper11
