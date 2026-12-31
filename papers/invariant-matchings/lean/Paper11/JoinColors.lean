import Mathlib.Data.Finset.Sort
import Paper11.JoinEdges
import Paper11.NameLoads

/-!
# Paper 11: sides, colors and degrees of the joined forest (Sections 7.4, 8.1 and 9.2)

The edge at a terminal and the map `α` have the missing color of the cell. The maps between `R` and `J` have colors different from it and from color 3. The maps
that join `R`, `J` and the layers to `S` have color 3. The maps between the copies of `S` have the colors different from 3 and `d + 1`. The step on the layers has
the color `d + 1`, and the other maps on the layers have the colors that the frame gives for the piece.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

theorem exists_palette {m : ℕ} (A : Finset (Fin m)) (n : ℕ) (h : n + A.card ≤ m) : ∃ f : Fin n → Fin m, Injective f ∧ ∀ j, f j ∉ A := by
  have h1 : n ≤ Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨t, ht, hn⟩ := Finset.exists_subset_card_eq h1
  exact ⟨t.orderEmbOfFin hn, (t.orderEmbOfFin hn).injective, fun j => Finset.mem_compl.1 (ht (t.orderEmbOfFin_mem hn j))⟩

theorem locallyConstant_sigma {ι α : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] {f : (Σ i, A i) → α} (h : ∀ i, IsLocallyConstant fun x => f ⟨i, x⟩) :
    IsLocallyConstant f := IsLocallyConstant.iff_isOpen_fiber.2 fun v => isOpen_sigma_iff.2 fun i => (h i).isOpen_fiber v

/-- A swap of sets on different sides changes the side. -/
theorem IsSwap.changes {X : Type*} [TopologicalSpace X] {A B : Set X} {τ : X → X} (h : IsSwap A B τ) {side : X → Bool} {s : Bool} (hA : ∀ x ∈ A, side x = s)
    (hB : ∀ x ∈ B, side x = !s) : ∀ x ∈ A ∪ B, side (τ x) = !side x := by
  rintro x (hx | hx)
  · rw [hB _ (h.left x hx), hA x hx]
  · rw [hA _ (h.right x hx), hB x hx, Bool.not_not]

namespace Par

variable (p : Par)

theorem three_ne_star : p.three ≠ cStar p.d := fun h => by
  have h2 := congrArg Fin.val h
  have h3 := p.three_le
  simp only [cThree, cStar] at h2
  omega

theorem exists_rjPal (c : Fin (p.d + 1)) : ∃ f : Fin (p.d - 2) → Fin (p.d + 1), Injective f ∧ ∀ j, f j ∉ ({c, p.three} : Finset (Fin (p.d + 1))) :=
  exists_palette _ _ (by have h1 := Finset.card_le_two (a := c) (b := p.three); have h2 := p.three_le; omega)

theorem exists_ssPal : ∃ f : Fin (p.d - 1) → Fin (p.d + 1), Injective f ∧ ∀ j, f j ∉ ({p.three, cStar p.d} : Finset (Fin (p.d + 1))) :=
  exists_palette _ _ (by have h1 := Finset.card_le_two (a := p.three) (b := cStar p.d); have h2 := p.three_le; omega)

/-- The colors of the maps between `R` and `J` in the class of the missing color `c`. -/
noncomputable def rjPal (c : Fin (p.d + 1)) : Fin (p.d - 2) → Fin (p.d + 1) := (p.exists_rjPal c).choose
/-- The colors of the maps between `S⁰` and `S¹`. -/
noncomputable def ssPal : Fin (p.d - 1) → Fin (p.d + 1) := p.exists_ssPal.choose

theorem rjPal_inj (c : Fin (p.d + 1)) : Injective (p.rjPal c) := (p.exists_rjPal c).choose_spec.1
theorem rjPal_ne (c : Fin (p.d + 1)) (j : Fin (p.d - 2)) : p.rjPal c j ≠ c := fun h => (p.exists_rjPal c).choose_spec.2 j (by
  rw [show (p.exists_rjPal c).choose j = c from h]; simp)
theorem rjPal_three (c : Fin (p.d + 1)) (j : Fin (p.d - 2)) : p.rjPal c j ≠ p.three := fun h => (p.exists_rjPal c).choose_spec.2 j (by
  rw [show (p.exists_rjPal c).choose j = p.three from h]; simp)
theorem ssPal_inj : Injective p.ssPal := p.exists_ssPal.choose_spec.1
theorem ssPal_three (j : Fin (p.d - 1)) : p.ssPal j ≠ p.three := fun h => p.exists_ssPal.choose_spec.2 j (by
  rw [show p.exists_ssPal.choose j = p.three from h]; simp)
theorem ssPal_star (j : Fin (p.d - 1)) : p.ssPal j ≠ cStar p.d := fun h => p.exists_ssPal.choose_spec.2 j (by
  rw [show p.exists_ssPal.choose j = cStar p.d from h]; simp)

/-- The first local color. -/
def fst : Fin (p.d - 2) := ⟨0, by have := p.three_le; omega⟩
/-- The further local colors. -/
def nxt (j : Fin (p.d - 3)) : Fin (p.d - 2) := ⟨j.1 + 1, by omega⟩
/-- The first two colors on `S`. -/
def fst' (b : Bool) : Fin (p.d - 1) := ⟨b.toNat, by have := p.three_le; have := b.toNat_le; omega⟩
/-- The further colors on `S`. -/
def nxt' (j : Fin (p.d - 3)) : Fin (p.d - 1) := ⟨j.1 + 2, by omega⟩

theorem fst_ne_nxt (j : Fin (p.d - 3)) : p.fst ≠ p.nxt j := fun h => by have := congrArg Fin.val h; simp [fst, nxt] at this
theorem nxt_inj : Injective p.nxt := fun i j h => Fin.ext (by have := congrArg Fin.val h; simpa [nxt] using this)
theorem fst'_ne_nxt' (b : Bool) (j : Fin (p.d - 3)) : p.fst' b ≠ p.nxt' j := fun h => by
  have h1 := congrArg Fin.val h
  have h2 := b.toNat_le
  simp only [fst', nxt'] at h1; omega
theorem nxt'_inj : Injective p.nxt' := fun i j h => Fin.ext (by have := congrArg Fin.val h; simpa [nxt'] using this)
theorem fst'_inj : Injective p.fst' := fun b b' h => by
  have h1 : b.toNat = b'.toNat := congrArg Fin.val h
  cases b <;> cases b' <;> simp_all

end Par

namespace Frame

variable {p : Par} (S : Frame p)

/-- The missing color of the cell of a vertex. -/
def cellCol : S.Y → Fin (p.d + 1)
  | ⟨.old _, q⟩ => (cellOf (Kind.forget q.1)).1
  | ⟨.xx _ _, z⟩ => (cellOf (Kind.forget z.1.1)).1
  | _ => 0

/-- The piece of a vertex. -/
def pieceAt : S.Y → S.Pe
  | ⟨.kk _, q⟩ => S.pc q
  | _ => S.pc (0, S.p₀)

theorem cellCol_lc : IsLocallyConstant S.cellCol := locallyConstant_sigma fun a => by
  match a with
  | .old i => exact ((locallyConstant_cellOf i).comp Prod.fst).comp_continuous (Kind.continuous_forget.comp continuous_fst)
  | .xx i _ => exact ((locallyConstant_cellOf i).comp Prod.fst).comp_continuous (Kind.continuous_forget.comp (continuous_subtypeVal.comp continuous_fst))
  | .ss _ => exact IsLocallyConstant.const _
  | .kk _ => exact IsLocallyConstant.const _

theorem pieceAt_lc : IsLocallyConstant S.pieceAt := locallyConstant_sigma fun a => by
  match a with
  | .old _ => exact IsLocallyConstant.const _
  | .xx _ _ => exact IsLocallyConstant.const _
  | .ss _ => exact IsLocallyConstant.const _
  | .kk _ => exact S.pc_lc

/-- **The colors of the edges.** -/
noncomputable def colOf : NN p → S.Y → Fin (p.d + 1)
  | .inl (.inl (.old _ c)), _ => (c : Fin (p.d + 1))
  | .inl (.inl (.term _)), y => S.cellCol y
  | .inl (.inl (.rj _)), y => p.rjPal (S.cellCol y) p.fst
  | .inl (.inl (.ss b)), _ => p.ssPal (p.fst' b)
  | .inl (.inl (.kk false)), y => S.pal (S.pieceAt y) p.fst
  | .inl (.inl (.kk true)), _ => cStar p.d
  | .inl (.inr _), _ => p.three
  | .inr (.rj _ j), y => p.rjPal (S.cellCol y) (p.nxt j)
  | .inr (.ss j), _ => p.ssPal (p.nxt' j)
  | .inr (.kk j), y => S.pal (S.pieceAt y) (p.nxt j)
  | .inr (.rs _), _ => p.three
  | .inr (.ks _), _ => p.three
  | .inr .al, y => S.cellCol y

theorem colOf_lc : ∀ n, IsLocallyConstant (S.colOf n)
  | .inl (.inl (.old _ _)) => IsLocallyConstant.const _
  | .inl (.inl (.term _)) => S.cellCol_lc
  | .inl (.inl (.rj _)) => S.cellCol_lc.comp fun c => p.rjPal c p.fst
  | .inl (.inl (.ss _)) => IsLocallyConstant.const _
  | .inl (.inl (.kk false)) => S.pieceAt_lc.comp fun a => S.pal a p.fst
  | .inl (.inl (.kk true)) => IsLocallyConstant.const _
  | .inl (.inr _) => IsLocallyConstant.const _
  | .inr (.rj _ j) => S.cellCol_lc.comp fun c => p.rjPal c (p.nxt j)
  | .inr (.ss _) => IsLocallyConstant.const _
  | .inr (.kk j) => S.pieceAt_lc.comp fun a => S.pal a (p.nxt j)
  | .inr (.rs _) => IsLocallyConstant.const _
  | .inr (.ks _) => IsLocallyConstant.const _
  | .inr .al => S.cellCol_lc

/-! ### The sides -/

/-- The old edges change the side. -/
theorem treeSide_turn {i : Bool} {c : (p.kind i).Col} {x : (p.kind i).T} (hx : x ∈ Kind.act c) :
    Par.treeSide ((p.spec i).fullTurn c x) = !Par.treeSide x := (p.spec i).toColorGraph.changes c x hx

theorem treeSide_terminal {i : Bool} {x : (p.kind i).T} (hx : x ∈ (p.kind i).terminals) : Par.treeSide x = i := by
  have h1 := Par.mem_terminals.1 hx
  rw [Par.treeSide, levelSide, ite_eq_left (by rw [h1]; omega)]

theorem side_one (n : N1 p) : ∀ y ∈ S.one.act n, S.side (S.one.t n y) = !S.side y := by
  match n with
  | .old i c =>
    rintro _ ⟨q, hq, rfl⟩
    rw [show q = (q.1, q.2) from rfl, one_old]
    change Par.treeSide (Kind.forget (Kind.turnFun c q.1)) = !Par.treeSide (Kind.forget q.1)
    rw [Kind.forget_turnFun]; exact treeSide_turn hq
  | .term i =>
    exact (S.swap_term i).changes (s := i) (by rintro _ ⟨z, rfl⟩; exact treeSide_terminal z.1.2) (by rintro _ ⟨z, rfl⟩; rfl)
  | .rj i => exact (S.swap_rj i).changes (s := !i) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; exact (Bool.not_not i).symm)
  | .ss b => exact (S.swap_ss b).changes (s := false) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; rfl)
  | .kk b => exact (S.swap_kk b).changes (s := false) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; rfl)

variable {S} (J : S.Join)

theorem Join.side_two (e : Bool) : ∀ y ∈ J.two.sys.act e, S.side (J.two.sys.t e y) = !S.side y :=
  (J.two.swap e).changes (s := !e) (by rintro _ ⟨z, -, rfl⟩; rfl) (by rintro _ ⟨z, -, rfl⟩; exact (Bool.not_not e).symm)

theorem Join.side_three (n : N3 p) : ∀ y ∈ J.sys3.act n, S.side (J.sys3.t n y) = !S.side y := by
  match n with
  | .rj i j => exact (J.swap (.rj i j)).changes (s := !i) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; exact (Bool.not_not i).symm)
  | .ss j => exact (J.swap (.ss j)).changes (s := false) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; rfl)
  | .kk j => exact (J.swap (.kk j)).changes (s := false) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; rfl)
  | .rs i => exact (J.swap (.rs i)).changes (s := !i) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, -, rfl⟩; exact (Bool.not_not i).symm)
  | .ks i => exact (J.swap (.ks i)).changes (s := !i) (by rintro _ ⟨z, -, rfl⟩; rfl) (by rintro _ ⟨z, -, rfl⟩; exact (Bool.not_not i).symm)
  | .al => exact (J.swap .al).changes (s := false) (by rintro _ ⟨z, rfl⟩; rfl) (by rintro _ ⟨z, rfl⟩; rfl)

/-- **All edges join the two sides.** -/
theorem Join.changes : ∀ n, ∀ y ∈ J.sys.act n, S.side (J.sys.t n y) = !S.side y
  | .inl (.inl n) => S.side_one n
  | .inl (.inr e) => J.side_two e
  | .inr n => J.side_three n

end Frame

end Paper11
