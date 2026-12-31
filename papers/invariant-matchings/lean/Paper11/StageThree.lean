import Mathlib.Algebra.Order.Archimedean.Submonoid
import Paper11.StageTwo

/-!
# Paper 11, stage 3 of the construction of `Y` (Section 7.4)

The remaining maps are chosen together by the version of Lemma 5 for finite families:

* `rj i j`: the further maps between `R_{1-i}` and `J_i`, which respect the cells,
* `ss j` and `kk j`: the further maps between the copies of `S` and between the copies of the layers; the latter respect the pieces,
* `rs i`: the maps between `R_{1-i}` and the part of `S^i` over `A_i`, and `ks i`: the maps between `K_{1-i}` and the part of `S^i` over `A_2`,
* `al`: the map `α` from `J₀` to `J₁`, which respects the cells and carries the charge up to the point masses of formula (3).
-/

namespace Paper11

open Set Function Filter Topology Paper3 PartialForests BlockTreeSpec Charges

/-- The names of the edges of stage 3. -/
inductive N3 (p : Par)
  | rj (i : Bool) (j : Fin (p.d - 3))
  | ss (j : Fin (p.d - 3))
  | kk (j : Fin (p.d - 3))
  | rs (i : Bool)
  | ks (i : Bool)
  | al

/-- The names of stage 3 as a sum. -/
def N3.equiv (p : Par) : ((Bool × Fin (p.d - 3)) ⊕ (Fin (p.d - 3) ⊕ Fin (p.d - 3))) ⊕ ((Bool ⊕ Bool) ⊕ Unit) ≃ N3 p where
  toFun
    | .inl (.inl (i, j)) => .rj i j
    | .inl (.inr (.inl j)) => .ss j
    | .inl (.inr (.inr j)) => .kk j
    | .inr (.inl (.inl i)) => .rs i
    | .inr (.inl (.inr i)) => .ks i
    | .inr (.inr _) => .al
  invFun
    | .rj i j => .inl (.inl (i, j))
    | .ss j => .inl (.inr (.inl j))
    | .kk j => .inl (.inr (.inr j))
    | .rs i => .inr (.inl (.inl i))
    | .ks i => .inr (.inl (.inr i))
    | .al => .inr (.inr ())
  left_inv := by rintro ((⟨i, j⟩ | (j | j)) | ((i | i) | _)) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl

instance (p : Par) : Fintype (N3 p) := Fintype.ofEquiv _ (N3.equiv p)

/-- A filling pair stays filling if finitely many point masses are subtracted from the charge. -/
theorem FillsOn.sub_diracs {X ι : Type*} [TopologicalSpace X] [Fintype ι] {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]
    [Archimedean F] {κ : Charge X (F × Γ)} {A : Set X} (h : FillsOn κ A) (x : ι → X) (b : ι → Γ) :
    FillsOn (κ - Charge.sum fun i => Charge.dirac (x i) ((0 : F), b i)) A := by
  classical
  have h1 : ∀ s : Finset ι, FillsOn (κ - Charge.sum fun i => if i ∈ s then Charge.dirac (x i) ((0 : F), b i) else 0) A := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine h.congr fun U _ _ => ?_
      change κ U - ∑ i, (if i ∈ (∅ : Finset ι) then Charge.dirac (x i) ((0 : F), b i) else 0 : Charge X (F × Γ)) U = κ U
      rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (Finset.notMem_empty i)]; rfl, sub_zero]
    | insert a s ha ih =>
      refine (ih.sub_dirac (x a) (b a)).congr fun U _ _ => ?_
      change κ U - ∑ i, (if i ∈ insert a s then Charge.dirac (x i) ((0 : F), b i) else 0 : Charge X (F × Γ)) U =
        κ U - ∑ i, (if i ∈ s then Charge.dirac (x i) ((0 : F), b i) else 0 : Charge X (F × Γ)) U - Charge.dirac (x a) ((0 : F), b a) U
      have h2 : ∀ (t : Finset ι), ∑ i, (if i ∈ t then Charge.dirac (x i) ((0 : F), b i) else 0 : Charge X (F × Γ)) U =
          ∑ i ∈ t, Charge.dirac (x i) ((0 : F), b i) U := fun t => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ t), Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ t) fun i hi => by
          rw [ite_eq_right (Finset.mem_filter.1 hi).2]; rfl, add_zero]
      rw [h2, h2, Finset.sum_insert ha]
      abel
  refine (h1 Finset.univ).congr fun U _ _ => ?_
  change κ U - ∑ i, _ = κ U - ∑ i, _
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by dsimp only; rw [ite_eq_left (Finset.mem_univ i)])

namespace Frame

variable {p : Par} (S : Frame p)

/-! ### Cells and pieces -/

/-- The cell of a terminal: the missing color and the deficit. -/
def cellOf {i : Bool} (x : (p.kind i).T) : Fin (p.d + 1) × GBox p.g := (termColor p.d p.three_le (Par.rootStar x), termDeficit (Par.rootStar x))

theorem mem_cell_iff {i : Bool} {x : (p.kind i).T} (hx : x ∈ (p.kind i).terminals) {c : Fin (p.d + 1)} {z : GBox p.g} :
    x ∈ p.cell i c z ↔ cellOf x = (c, z) := by
  rw [Par.mem_cell]
  constructor
  · rintro ⟨-, h1, h2⟩; exact Prod.ext h1 h2
  · intro h; exact ⟨Par.mem_terminals.1 hx, congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem cellOf_ne_three {i : Bool} {x : (p.kind i).T} (hx : x ∈ (p.kind i).terminals) : (cellOf x).1 ≠ p.three := by
  obtain ⟨c, z, hc, h⟩ := Par.exists_cell hx
  rw [(mem_cell_iff hx).1 h]; exact hc

theorem locallyConstant_cellOf (i : Bool) : IsLocallyConstant (cellOf (p := p) (i := i)) :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun v => (Par.isClopen_star (fun s => (termColor p.d p.three_le s, termDeficit s) = v)).2

/-- The cell of a copy of a terminal, and the piece of a point of a layer. -/
def tag : S.Y → Option ((Fin (p.d + 1) × GBox p.g) ⊕ S.Pe)
  | ⟨.xx _ _, z⟩ => some (.inl (cellOf (Kind.forget z.1.1)))
  | ⟨.kk _, q⟩ => some (.inr (S.pc q))
  | _ => none

theorem isClopen_tag (t : Option ((Fin (p.d + 1) × GBox p.g) ⊕ S.Pe)) : IsClopen (S.tag ⁻¹' {t}) := by
  have h : ∀ a, IsClopen (Sigma.mk a ⁻¹' (S.tag ⁻¹' {t})) := fun a => ?_
  · exact ⟨isClosed_sigma_iff.2 fun a => (h a).1, isOpen_sigma_iff.2 fun a => (h a).2⟩
  match a with
  | .old _ => exact ⟨isClosed_const (p := none = t), isOpen_const (p := none = t)⟩
  | .xx i _ =>
    have h1 : IsLocallyConstant fun z : p.Th i × S.B.P => some (Sum.inl (β := S.Pe) (cellOf (Kind.forget z.1.1))) :=
      ((locallyConstant_cellOf i).comp_continuous (Kind.continuous_forget.comp (continuous_subtypeVal.comp continuous_fst))).comp fun v => some (Sum.inl v)
    exact h1.isClopen_fiber t
  | .ss _ => exact ⟨isClosed_const (p := none = t), isOpen_const (p := none = t)⟩
  | .kk _ => exact (S.pc_lc.comp fun a => some (Sum.inr (α := Fin (p.d + 1) × GBox p.g) a)).isClopen_fiber t

/-! ### The sets that are joined -/

/-- The sources of the maps of stage 3. -/
noncomputable def A3 : N3 p → Set S.Y
  | .rj i _ => range (S.xx i (!i))
  | .ss _ => range (S.ss false)
  | .kk _ => range (S.kk false)
  | .rs i => range (S.xx i (!i))
  | .ks i => S.kk (!i) '' {q | q.1 = 0}
  | .al => range (S.xx false false)

/-- The targets of the maps of stage 3. -/
noncomputable def B3 : N3 p → Set S.Y
  | .rj i _ => range (S.xx i i)
  | .ss _ => range (S.ss true)
  | .kk _ => range (S.kk true)
  | .rs i => S.ss i '' SSpace.over S.B (p.Qu false) (SSpace.sec i)
  | .ks i => S.ss i '' SSpace.over S.B (p.Qu false) 2
  | .al => range (S.xx true true)

theorem isClopen_layer : IsClopen {q : Fin (S.L + 1) × S.B.P | q.1 = 0} := (isClopen_discrete {(0 : Fin (S.L + 1))}).preimage continuous_fst

theorem isClopen_A3 : ∀ n, IsClopen (S.A3 n)
  | .rj i _ => (S.emb_xx i _).isClopen_range
  | .ss _ => (S.emb_ss _).isClopen_range
  | .kk _ => (S.emb_kk _).isClopen_range
  | .rs i => (S.emb_xx i _).isClopen_range
  | .ks _ => (S.emb_kk _).isClopen_image S.isClopen_layer
  | .al => (S.emb_xx _ _).isClopen_range

theorem isClopen_B3 : ∀ n, IsClopen (S.B3 n)
  | .rj i _ => (S.emb_xx i _).isClopen_range
  | .ss _ => (S.emb_ss _).isClopen_range
  | .kk _ => (S.emb_kk _).isClopen_range
  | .rs _ => (S.emb_ss _).isClopen_image (SSpace.isClopen_over _)
  | .ks _ => (S.emb_ss _).isClopen_image (SSpace.isClopen_over _)
  | .al => (S.emb_xx _ _).isClopen_range

theorem disjoint_A3 (n : N3 p) : Disjoint (S.A3 n) (S.B3 n) := by
  refine disjoint_left.2 ?_
  match n with
  | .rj i _ => rintro _ ⟨z, rfl⟩ ⟨z', h⟩; exact S.xx_ne i z z' h.symm
  | .ss _ => rintro _ ⟨z, rfl⟩ ⟨z', h⟩; cases congrArg Sigma.fst h
  | .kk _ => rintro _ ⟨z, rfl⟩ ⟨z', h⟩; cases congrArg Sigma.fst h
  | .rs i => rintro _ ⟨z, rfl⟩ ⟨z', -, h⟩; cases congrArg Sigma.fst h
  | .ks i => rintro _ ⟨z, -, rfl⟩ ⟨z', -, h⟩; cases congrArg Sigma.fst h
  | .al => rintro _ ⟨z, rfl⟩ ⟨z', h⟩; cases congrArg Sigma.fst h

/-- A point `x*_z` of `J₀(c_*, z)`. -/
theorem exists_star (z : GBox p.g) : ∃ x : p.Th false × S.B.P, x ∈ S.xxCell false (cStar p.d) z := by
  have h1 : cStar p.d ≠ p.three := fun h => by
    have h2 := congrArg Fin.val h
    have h3 := p.three_le
    simp only [cThree, cStar] at h2
    omega
  obtain ⟨x, hx⟩ := Par.cell_nonempty (p := p) (i := false) h1 z
  exact ⟨(⟨Kind.inf x, Par.cell_subset _ _ hx⟩, S.p₀), hx⟩

/-- **The points `x*_z`.** -/
noncomputable def starPt (z : GBox p.g) : p.Th false × S.B.P := (S.exists_star z).choose

theorem starPt_mem (z : GBox p.g) : S.starPt z ∈ S.xxCell false (cStar p.d) z := (S.exists_star z).choose_spec

/-- The point masses of formula (3). -/
noncomputable def defect : Charge S.Y S.Val := Charge.sum fun z => Charge.dirac (S.xx false false (S.starPt z)) (0, p.b z)

/-- The pairs of the sources: for `α` the point masses are subtracted. -/
noncomputable def κ3 : N3 p → Charge S.Y S.Val
  | .al => S.κ - S.defect
  | _ => S.κ

/-- The maps that respect the cells and the pieces. -/
def Respects : N3 p → Prop
  | .rj _ _ => True
  | .kk _ => True
  | .al => True
  | _ => False

theorem fillsOn_κ3 (n : N3 p) : FillsOn (S.κ3 n) (S.A3 n) := by
  have h := S.fillsOn_sub (S.A3 n)
  match n with
  | .rj _ _ => exact h
  | .ss _ => exact h
  | .kk _ => exact h
  | .rs _ => exact h
  | .ks _ => exact h
  | .al => exact h.sub_diracs _ _

/-! ### The maps exist one by one -/

/-- The swaps that respect the cells and the pieces, where this is required. -/
def allowed (n : N3 p) : Set (SwapSpace (S.κ3 n) S.κ (S.A3 n) (S.B3 n)) := {θ | Respects n → ∀ y, S.tag (θ.1 y) = S.tag y}

theorem isOpen_allowed (n : N3 p) : IsOpen (S.allowed n) := by
  by_cases h : Respects n
  · have h1 : S.allowed n = ⋂ t, {θ | θ.1 ⁻¹' (S.tag ⁻¹' {t}) = S.tag ⁻¹' {t}} := by
      ext θ
      rw [mem_iInter]
      constructor
      · intro h2 t
        ext y
        change S.tag (θ.1 y) = t ↔ S.tag y = t
        rw [h2 h y]
      · intro h2 _ y
        exact (Set.ext_iff.1 (h2 (S.tag y)) y).2 rfl
    rw [h1]
    refine isOpen_iInter_of_finite fun t => ?_
    have h3 := (locallyConstant_preimage (S.isClopen_tag t)).isOpen_fiber (S.tag ⁻¹' {t})
    exact h3.preimage continuous_subtypeVal
  · rw [show S.allowed n = univ from eq_univ_of_forall fun θ h' => absurd h' h]
    exact isOpen_univ

theorem κ_range_xx (i s : Bool) : S.κ (range (S.xx i s)) = S.xxPair i univ := by rw [← image_univ, κ_xx]

theorem κ_layer (s : Bool) : S.κ (S.kk s '' {q | q.1 = 0}) = ((bracket p.d : S.B.K), -(p.d : ℚ) • p.one) := by
  rw [κ_kk, ← total_layer, ← kkPair_layer S 0]
  congr 1
  ext ⟨l, x⟩
  constructor
  · rintro h; exact ⟨x, mem_univ _, Prod.ext (Eq.symm h) rfl⟩
  · rintro ⟨x', -, h⟩; exact (congrArg Prod.fst h).symm

/-- The charge of the point masses in a cell of `J₀`. -/
theorem defect_cell (c : Fin (p.d + 1)) (z : GBox p.g) : S.defect (S.xx false false '' S.xxCell false c z) = (0, cellCharge p false c z) := by
  classical
  change ∑ z', Charge.dirac (S.xx false false (S.starPt z')) ((0 : S.B.K), p.b z') _ = _
  have h1 : ∀ z', S.xx false false (S.starPt z') ∈ S.xx false false '' S.xxCell false c z ↔ c = cStar p.d ∧ z = z' := fun z' => by
    rw [(S.emb_xx false false).inj.mem_set_image]
    have h2 := (mem_cell_iff (S.starPt z').1.2).1 (S.starPt_mem z')
    refine Iff.trans (mem_cell_iff (S.starPt z').1.2) ?_
    rw [h2, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  by_cases hc : c = cStar p.d
  · rw [Finset.sum_eq_single z, Charge.dirac_of_mem ((h1 z).2 ⟨hc, rfl⟩), cellCharge, ite_eq_left ⟨rfl, hc⟩]
    · intro z' _ hz
      exact Charge.dirac_of_notMem (fun h => hz ((h1 z').1 h).2.symm) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [cellCharge, ite_eq_right fun h => hc h.2]
    exact Finset.sum_eq_zero fun z' _ => Charge.dirac_of_notMem (fun h => hc ((h1 z').1 h).1) _

theorem iUnion_xxCell (i s : Bool) : ⋃ v : Fin (p.d + 1) × GBox p.g, S.xx i s '' S.xxCell i v.1 v.2 = range (S.xx i s) := by
  rw [← image_iUnion, ← image_univ]
  congr 1
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨c, z, -, h⟩ := Par.exists_cell x.1.2
  exact mem_iUnion.2 ⟨(c, z), h⟩

theorem tag_of_cell {i s : Bool} {c : Fin (p.d + 1)} {z : GBox p.g} {y : S.Y} (hy : y ∈ S.xx i s '' S.xxCell i c z) : S.tag y = some (.inl (c, z)) := by
  obtain ⟨x, hx, rfl⟩ := hy
  change some (Sum.inl (cellOf (Kind.forget x.1.1))) = _
  rw [(mem_cell_iff x.1.2).1 hx]

/-- **The map `α` for a single choice**: a union of maps of the cells. -/
theorem exists_al : (S.allowed .al).Nonempty := by
  have h1 : ∀ v : Fin (p.d + 1) × GBox p.g, ∃ τ, IsSwap (S.xx false false '' S.xxCell false v.1 v.2) (S.xx true true '' S.xxCell true v.1 v.2) τ ∧
      Carries (S.κ - S.defect) S.κ (S.xx false false '' S.xxCell false v.1 v.2) τ := fun ⟨c, z⟩ => by
    refine exists_swap ((S.emb_xx _ _).isClopen_image (S.isClopen_xxCell _ c z)) ((S.emb_xx _ _).isClopen_image (S.isClopen_xxCell _ c z)) ?_
      ((S.fillsOn_κ3 .al).mono (image_subset_range _ _)) (S.fillsOn_sub _) ?_
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩; cases congrArg Sigma.fst h
    · change S.κ _ - S.defect _ = _
      rw [κ_xx, κ_xx, (S.total_xx false c z).2, (S.total_xx true c z).2, defect_cell]
      refine Prod.ext (sub_zero _) ((sub_self _).trans ?_)
      change _ = cellCharge p true c z
      rw [cellCharge, ite_eq_right fun h => Bool.noConfusion h.1]
  choose σ hσ hc using h1
  have hU : ∀ v : Fin (p.d + 1) × GBox p.g, IsClopen (S.xx false false '' S.xxCell false v.1 v.2) := fun v =>
    (S.emb_xx _ _).isClopen_image (S.isClopen_xxCell _ _ _)
  have hV : ∀ v : Fin (p.d + 1) × GBox p.g, IsClopen (S.xx true true '' S.xxCell true v.1 v.2) := fun v =>
    (S.emb_xx _ _).isClopen_image (S.isClopen_xxCell _ _ _)
  have ht : ∀ v : Fin (p.d + 1) × GBox p.g, ∀ y ∈ S.xx false false '' S.xxCell false v.1 v.2 ∪ S.xx true true '' S.xxCell true v.1 v.2, S.tag y = some (.inl v) := by
    rintro v y (hy | hy)
    · exact S.tag_of_cell hy
    · exact S.tag_of_cell hy
  have hd : Pairwise (Disjoint on fun v : Fin (p.d + 1) × GBox p.g => S.xx false false '' S.xxCell false v.1 v.2 ∪ S.xx true true '' S.xxCell true v.1 v.2) :=
    fun v v' hv => disjoint_left.2 fun y hy hy' => hv (Sum.inl.inj (Option.some.inj ((ht v y hy).symm.trans (ht v' y hy'))))
  obtain ⟨τ, h2, h3⟩ := IsSwap.glue hU hV hd hσ
  have h4 := Carries.glue hU hd h2 hσ h3 hc
  rw [iUnion_xxCell, iUnion_xxCell] at h2
  rw [iUnion_xxCell] at h4
  refine ⟨⟨⟨τ, h2.cont⟩, h2, h4⟩, fun _ y => ?_⟩
  change S.tag (τ y) = S.tag y
  by_cases hy : ∃ v : Fin (p.d + 1) × GBox p.g, y ∈ S.xx false false '' S.xxCell false v.1 v.2 ∪ S.xx true true '' S.xxCell true v.1 v.2
  · obtain ⟨v, hy⟩ := hy
    rw [h3 v y hy, ht v y hy, ht v _ ((hσ v).mem hy)]
  · rw [h2.off y]
    · intro h
      rw [← iUnion_xxCell] at h
      obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact hy ⟨v, Or.inl hv⟩
    · intro h
      rw [← iUnion_xxCell] at h
      obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact hy ⟨v, Or.inr hv⟩

/-- Every map of stage 3 can be chosen by itself. -/
theorem allowed_nonempty (n : N3 p) : (S.allowed n).Nonempty := by
  match n with
  | .rj i j =>
    refine ⟨⟨⟨_, (S.swap_rj i).cont⟩, S.swap_rj i, carries_link (S.emb_xx i _) (S.emb_xx i _) (S.xx_ne i) fun V _ => ?_⟩, fun _ y => ?_⟩
    · exact (S.κ_xx i i V).trans (S.κ_xx i (!i) V).symm
    · change S.tag (link (S.xx i (!i)) (S.xx i i) y) = _
      by_cases h : y ∈ range (S.xx i (!i)) ∪ range (S.xx i i)
      · obtain ⟨z, (⟨rfl, h1⟩ | ⟨rfl, h1⟩)⟩ := link_cases (S.emb_xx i _) (S.emb_xx i _) (S.xx_ne i) h <;> rw [h1] <;> rfl
      · rw [link_off (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')]
  | .ss j =>
    have h1 := S.swap_ss false
    rw [range_ss'] at h1
    refine ⟨⟨⟨_, h1.cont⟩, h1, carries_link (S.emb_ss _) (S.emb_ss' false) (S.ss_ne false) fun V _ => ?_⟩, fun h => h.elim⟩
    change S.κ (S.ss true ∘ id '' V) = _
    rw [comp_id, κ_ss]; exact (S.κ_ss false V).symm
  | .kk j =>
    have h1 := S.swap_kk false
    rw [range_kk'] at h1
    refine ⟨⟨⟨_, h1.cont⟩, h1, carries_link (S.emb_kk _) (S.emb_kk' false) (S.kk_ne false) fun V _ => ?_⟩, fun _ y => ?_⟩
    · change S.κ (S.kk true ∘ id '' V) = _
      rw [comp_id, κ_kk]; exact (S.κ_kk false V).symm
    · change S.tag (link (S.kk false) (S.kk true ∘ S.stepK false) y) = _
      by_cases h : y ∈ range (S.kk false) ∪ range (S.kk true ∘ S.stepK false)
      · obtain ⟨z, (⟨rfl, h1⟩ | ⟨rfl, h1⟩)⟩ := link_cases (S.emb_kk _) (S.emb_kk' false) (S.kk_ne false) h <;> rw [h1] <;> rfl
      · rw [link_off (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')]
  | .rs i =>
    obtain ⟨τ, h1, h2⟩ := exists_swap (S.isClopen_A3 (.rs i)) (S.isClopen_B3 (.rs i)) (S.disjoint_A3 (.rs i)) (S.fillsOn_κ3 (.rs i)) (S.fillsOn_sub _) (by
      change S.κ (range (S.xx i (!i))) = S.κ (S.ss i '' SSpace.over S.B (p.Qu false) (SSpace.sec i))
      rw [κ_range_xx, κ_ss, total_xx_all]
      cases i
      · exact S.total_ss_all.1.symm
      · exact S.total_ss_all.2.1.symm)
    exact ⟨⟨⟨τ, h1.cont⟩, h1, h2⟩, fun h => h.elim⟩
  | .ks i =>
    obtain ⟨τ, h1, h2⟩ := exists_swap (S.isClopen_A3 (.ks i)) (S.isClopen_B3 (.ks i)) (S.disjoint_A3 (.ks i)) (S.fillsOn_κ3 (.ks i)) (S.fillsOn_sub _) (by
      change S.κ (S.kk (!i) '' {q | q.1 = 0}) = S.κ (S.ss i '' SSpace.over S.B (p.Qu false) 2)
      rw [κ_layer, κ_ss]
      exact S.total_ss_all.2.2.symm)
    exact ⟨⟨⟨τ, h1.cont⟩, h1, h2⟩, fun h => h.elim⟩
  | .al => exact S.exists_al

/-! ### The whole graph -/

/-- **The joined forest**: the maps of stages 2 and 3. -/
structure Join (S : Frame p) where
  two : S.Two
  map : N3 p → S.Y → S.Y
  swap : ∀ n, IsSwap (S.A3 n) (S.B3 n) (map n)
  carries : ∀ n, Carries (S.κ3 n) S.κ (S.A3 n) (map n)
  respects : ∀ n, Respects n → ∀ y, S.tag (map n y) = S.tag y
  forest : ((S.one.sum two.sys).sum ⟨fun n => S.A3 n ∪ S.B3 n, map, fun n => (swap n).isInv⟩).Forest

instance : Finite (N1 p ⊕ Bool) := inferInstance

/-- **The construction of Section 7** can be carried out. -/
theorem exists_join : Nonempty S.Join := by
  obtain ⟨T, hT⟩ := S.exists_two
  obtain ⟨θ, h1, h2⟩ := exists_family (κ := S.κ3) (κ' := fun _ => S.κ) (A := S.A3) (B := S.B3) (S.top_one.sum T.top) hT S.isClopen_A3 S.isClopen_B3
    S.disjoint_A3 S.fillsOn_κ3 (fun n => S.fillsOn_sub _) (N := S.allowed) S.isOpen_allowed S.allowed_nonempty
  exact ⟨⟨T, fun n => (θ n).1, fun n => (θ n).2.1, fun n => (θ n).2.2, fun n h y => h1 n h y, h2⟩⟩

end Frame

end Paper11
