import Paper11.CorEight
import Paper3.ChargesInitT0

/-!
# Paper 11: the charges on the old trees (Section 7.1)

The measure `ν_i` on the marked trees gives a charge with rational values. Paper 3 has a charge `init` on the unmarked trees of the forest 0. It is invariant
under the old edges, the cell `(c, z)` has the value `b_z` for `c = c_*` and zero otherwise, and the two sides differ by the vector with all entries one.
-/

namespace Paper11

open Set Paper3 PartialForests BlockTreeSpec Charges MeasureTheory
open scoped ENNReal

/-- A measure with rational values on clopen sets as a charge. -/
noncomputable def Charge.ofMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (h : ∀ U, IsClopen U → IsRat (μ U)) : Charge X ℚ where
  toFun U := open Classical in if hU : IsClopen U then (h U hU).choose else 0
  union' U V hU hV hd := by
    rw [dite_eq_left hU, dite_eq_left hV, dite_eq_left (hU.union hV)]
    obtain ⟨h1, h2⟩ := (h U hU).choose_spec
    obtain ⟨h3, h4⟩ := (h V hV).choose_spec
    obtain ⟨h5, h6⟩ := (h _ (hU.union hV)).choose_spec
    have h7 := measure_union (μ := μ) hd hV.2.measurableSet
    rw [h6, h2, h4, ← ENNReal.ofReal_add (by exact_mod_cast h1) (by exact_mod_cast h3),
      ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast h5) (by exact_mod_cast add_nonneg h1 h3)] at h7
    exact_mod_cast h7

theorem Charge.ofMeasure_spec {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (h : ∀ U, IsClopen U → IsRat (μ U))
    {U : Set X} (hU : IsClopen U) : 0 ≤ Charge.ofMeasure μ h U ∧ μ U = ENNReal.ofReal (Charge.ofMeasure μ h U : ℚ) := by
  have h1 : Charge.ofMeasure μ h U = (h U hU).choose := dite_eq_left hU
  rw [h1]; exact (h U hU).choose_spec

namespace Par

variable (p : Par) (i : Bool)

/-- The measure `ν_i` as a rational charge. -/
noncomputable def treeMass : Charge (p.kind i).H ℚ := Charge.ofMeasure (p.nu i) proposition7_one.2.2.2.1

variable {p i}

theorem treeMass_nonneg {U : Set (p.kind i).H} (hU : IsClopen U) : 0 ≤ p.treeMass i U := (Charge.ofMeasure_spec _ _ hU).1
theorem nu_eq {U : Set (p.kind i).H} (hU : IsClopen U) : p.nu i U = ENNReal.ofReal (p.treeMass i U : ℚ) := (Charge.ofMeasure_spec _ _ hU).2

theorem treeMass_eq {U : Set (p.kind i).H} (hU : IsClopen U) {q : ℚ} (hq : 0 ≤ q) (h : p.nu i U = ENNReal.ofReal q) : p.treeMass i U = q := by
  rw [nu_eq hU, ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast treeMass_nonneg hU) (by exact_mod_cast hq)] at h
  exact_mod_cast h

theorem treeMass_pos {U : Set (p.kind i).H} (hU : IsClopen U) (hne : U.Nonempty) : 0 < p.treeMass i U := by
  have h := proposition7_one.2.2.2.2 U hU hne
  rw [nu_eq hU, ENNReal.ofReal_pos] at h
  exact_mod_cast h

/-- The mass is invariant under the old edges. -/
theorem treeMass_turn (c : (p.kind i).Col) {U : Set (p.kind i).H} (hU : IsClopen U) : p.treeMass i (Kind.turnFun c ⁻¹' U) = p.treeMass i U := by
  have hU' : IsClopen (Kind.turnFun c ⁻¹' U) := hU.preimage (Kind.continuous_turnFun c)
  refine treeMass_eq hU' (treeMass_nonneg hU) ?_
  have h := congrArg (fun μ : Measure (p.kind i).H => μ U) (proposition7_one.1 c)
  simp only [Measure.map_apply (Kind.turn c).continuous.measurable hU.2.measurableSet] at h
  rw [← nu_eq hU]; exact h

/-- The image of the mass under `φ`. -/
theorem treeMass_forget {V : Set (p.kind i).T} (hV : IsClopen V) : p.treeMass i (Kind.forget ⁻¹' V) = p.baseCharge i V := by
  refine treeMass_eq (hV.preimage Kind.continuous_forget) (baseCharge_nonneg hV) ?_
  have h := congrArg (fun μ : Measure (p.kind i).T => μ V) (proposition7_two (p := p) (i := i)).1
  simp only [Measure.map_apply Kind.continuous_forget.measurable hV.2.measurableSet] at h
  rw [← base_apply hV]; exact h

theorem isClopen_lift' {V : Set (p.kind i).T} (hV : IsClopen V) (r : ℤ) : IsClopen (Kind.lift V r) :=
  (hV.preimage Kind.continuous_forget).inter ((Mk.isClopen_singleton r).preimage (Kind.continuous_mark _ _))

/-- The mass of a lift. -/
theorem treeMass_lift {V : Set (p.kind i).T} (hV : IsClopen V) (hVt : V ⊆ (p.kind i).terminals) (r : ℤ) :
    p.treeMass i (Kind.lift V r) = χ p.d r / p.d * p.baseCharge i V := by
  have h1 : (0 : ℚ) ≤ χ p.d r / p.d := div_nonneg (χ_pos p.one_le_d r).le (Nat.cast_nonneg _)
  refine treeMass_eq (isClopen_lift' hV r) (mul_nonneg h1 (baseCharge_nonneg hV)) ?_
  rw [nu, Kind.marked_lift _ hV.2.measurableSet hVt, base_apply hV, ← ENNReal.ofReal_mul (by exact_mod_cast h1), ← Rat.cast_mul]

/-- The terminals have the mass `d`. -/
theorem baseCharge_terminals : p.baseCharge i (p.kind i).terminals = p.d := by
  have h1 : (p.kind i).terminals = {x | level x = p.top} := by
    ext x; rw [mem_terminals]; exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [h1, baseCharge_level, mass_top]

/-! ### The first charge -/

variable (p)

/-- The group `Γ` of the values of the first charge. -/
abbrev Fam := GDecomp p.g

/-- **The initial charge** of Paper 3 on the unmarked trees of the forest 0. -/
noncomputable def init : Charge (p.kind false).T (p.Fam → ℚ) := Charge.ofPaper3 (initChargeT0 p.three_le p.one_le p.a0 p.a1 p.g)

/-- The vector `b_z`, which counts the entries `z` of a tuple. -/
noncomputable abbrev b (z : GBox p.g) : p.Fam → ℚ := bVec z

/-- The vector with all entries one. -/
abbrev one : p.Fam → ℚ := oneVec

variable {p}

theorem init_turn (c : (p.kind false).Col) {U : Set (p.kind false).T} (hU : IsClopen U) : p.init ((p.spec false).fullTurn c ⁻¹' U) = p.init U := by
  have hU' : IsClopen ((p.spec false).fullTurn c ⁻¹' U) := hU.preimage ((p.spec false).fullTurn c).continuous
  have h1 := initChargeT0_invariant p.three_le p.one_le p.a0 p.a1 p.g c ⟨_, hU'⟩
  rw [init, Charge.ofPaper3_apply _ hU', Charge.ofPaper3_apply _ hU, ← h1]
  exact ClopenCharge.val_eq_of_eq _ _ _ (Set.image_preimage_eq U ((p.spec false).fullTurn c).surjective)

/-- The values of the initial charge on the cells. -/
theorem init_cell (c : Fin (p.d + 1)) (z : GBox p.g) : p.init (p.cell false c z) = if c = cStar p.d then p.b z else 0 := by
  rw [init, Charge.ofPaper3_apply _ (isClopen_cell c z)]
  exact initChargeT0_termCell p.three_le p.one_le p.a0 p.a1 p.g c z

/-- The side of an unmarked tree. -/
def treeSide (x : (p.kind i).T) : Bool := levelSide i (level x)

theorem isClopen_treeSide (s : Bool) : IsClopen {x : (p.kind i).T | treeSide x = s} :=
  (isClopen_discrete {l | levelSide i l = s}).preimage (Kind.continuous_typ _)

/-- The initial charge of side 0 exceeds that of side 1 by the vector of ones. -/
theorem init_side : p.init {x | treeSide x = false} - p.init {x | treeSide x = true} = p.one := by
  rw [init, Charge.ofPaper3_apply _ (isClopen_treeSide false), Charge.ofPaper3_apply _ (isClopen_treeSide true)]
  exact initChargeT0_side_diff p.three_le p.one_le p.a0 p.a1 p.g

/-- The sum of the `b_z` is `d` times the vector of ones. -/
theorem sum_b : ∑ z, p.b z = (p.d : ℚ) • p.one := sum_bVec p.g

/-- The terminals of the forest 0 are the disjoint union of the cells with a color different from `3`. -/
theorem terminals_eq : (p.kind i).terminals = ⋃ cz : Fin (p.d + 1) × GBox p.g, p.cell i cz.1 cz.2 := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨c, z, -, h⟩ := exists_cell hx
    exact ⟨(c, z), h⟩
  · rintro ⟨cz, h⟩; exact cell_subset _ _ h

theorem init_terminals : p.init (p.kind false).terminals = (p.d : ℚ) • p.one := by
  rw [terminals_eq, p.init.iUnion _ (fun cz => isClopen_cell _ _) fun cz cz' h => cell_disjoint h, Fintype.sum_prod_type,
    Fintype.sum_eq_single (cStar p.d)]
  · rw [← sum_b]
    exact Finset.sum_congr rfl fun z _ => by rw [init_cell, ite_eq_left rfl]
  · intro c hc
    exact Finset.sum_eq_zero fun z _ => by rw [init_cell, ite_eq_right hc]

/-- The mass of the even levels exceeds the mass of the odd levels by one. -/
theorem baseCharge_side : p.baseCharge i {x | treeSide x = i} - p.baseCharge i {x | treeSide x = !i} = 1 := by
  have h1 : ∀ s, p.baseCharge i {x | treeSide x = s} = ∑ j ∈ Finset.univ.filter fun j : Fin (2 * p.m + 1) => levelSide i j = s, p.mass j := fun s => by
    have h2 : {x : (p.kind i).T | treeSide x = s} = ⋃ j ∈ Finset.univ.filter fun j : Fin (2 * p.m + 1) => levelSide i j = s, {x | level x = j} := by
      ext x; simp [treeSide]
    rw [h2, (p.baseCharge i).biUnion _ (fun j => {x : (p.kind i).T | level x = j}) (fun j _ => (isClopen_discrete {j}).preimage (Kind.continuous_typ _)) fun j _ k _ hjk =>
      disjoint_left.2 fun x (hj : level x = j) (hk : level x = k) => hjk (hj.symm.trans hk)]
    exact Finset.sum_congr rfl fun j _ => baseCharge_level j
  have h3 : ∀ j : Fin (2 * p.m + 1), levelSide i j = i ↔ j.1 % 2 = 0 := fun j => by
    rw [levelSide]; split_ifs with h <;> simp [h]
  have h4 : ∀ j : Fin (2 * p.m + 1), levelSide i j = !i ↔ j.1 % 2 ≠ 0 := fun j => by
    rw [levelSide]; split_ifs with h <;> simp [h]
  rw [h1, h1, Finset.filter_congr fun j _ => h3 j, Finset.filter_congr fun j _ => h4 j]
  convert sum_levelMass_even_sub_odd (d := p.d) p.one_le_d p.m using 2

end Par

end Paper11
