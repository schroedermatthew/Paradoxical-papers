import Paper11.UnmarkedMeasure

/-!
# Paper 11, Proposition 7 (Sections 6.2 and 6.6)

The measure `nu i` on the marked trees of the forest `i`. It is invariant under the old edges, rational on clopen sets and positive on nonempty ones, and
the marks form a layer that is independent of the unmarked tree at a terminal root.
-/

namespace Paper11

open Set Paper3 PartialForests BlockTreeSpec Charges MeasureTheory
open scoped ENNReal

namespace Par

variable (p : Par) (i : Bool)

/-- **The measure `ν_i`** on the marked trees. -/
noncomputable def nu : Measure (p.kind i).H := Kind.marked (p.base i)

instance : IsFiniteMeasure (p.nu i) := Kind.instFiniteMarked (p.base i)

/-- The cell `(c, z)` of marked terminals. -/
def theta (c : Fin (p.d + 1)) (z : GBox p.g) : Set (p.kind i).H := Kind.forget ⁻¹' p.cell i c z

/-- The slice `r` of the cell `(c, z)`: the terminals with the missing mark `r`. -/
def slice (c : Fin (p.d + 1)) (z : GBox p.g) (r : ℤ) : Set (p.kind i).H := Kind.lift (p.cell i c z) r

/-- The part `Q_i(c, z)` of the cell with infinite marks. -/
def qset (c : Fin (p.d + 1)) (z : GBox p.g) : Set (p.kind i).H := p.theta i c z ∩ Kind.zset

variable {p i}

theorem isClopen_theta (c : Fin (p.d + 1)) (z : GBox p.g) : IsClopen (p.theta i c z) := (isClopen_cell c z).preimage Kind.continuous_forget

theorem mem_slice {c : Fin (p.d + 1)} {z : GBox p.g} {r : ℤ} {q : (p.kind i).H} :
    q ∈ p.slice i c z r ↔ q ∈ p.theta i c z ∧ Kind.mark q RWord.nil none = r := Iff.rfl

theorem isClopen_slice (c : Fin (p.d + 1)) (z : GBox p.g) (r : ℤ) : IsClopen (p.slice i c z r) :=
  (isClopen_theta c z).inter ((Mk.isClopen_singleton r).preimage (Kind.continuous_mark _ _))

/-- A terminal with a finite missing mark has finite marks, and a terminal with infinite marks lies in no slice. -/
theorem theta_eq (c : Fin (p.d + 1)) (z : GBox p.g) : p.theta i c z = p.qset i c z ∪ ⋃ r, p.slice i c z r := by
  ext q
  constructor
  · intro hq
    by_cases h : Kind.mark q RWord.nil none = OnePoint.infty
    · exact Or.inl ⟨hq, Kind.mem_zset_of (cell_subset c z hq) h⟩
    · obtain ⟨r, hr⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact Or.inr (mem_iUnion.2 ⟨r, hq, hr.symm⟩)
  · rintro (hq | hq)
    · exact hq.1
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hq
      exact hr.1

theorem slice_disjoint {c : Fin (p.d + 1)} {z : GBox p.g} {r r' : ℤ} (h : r ≠ r') : Disjoint (p.slice i c z r) (p.slice i c z r') :=
  disjoint_left.2 fun _ h1 h2 => h (OnePoint.coe_injective (h1.2.symm.trans h2.2))

theorem slice_disjoint_zset {c : Fin (p.d + 1)} {z : GBox p.g} {r : ℤ} : Disjoint (p.slice i c z r) Kind.zset :=
  disjoint_left.2 fun _ h1 h2 => OnePoint.infty_ne_coe r ((h2 _ _).symm.trans h1.2)

/-- **Proposition 7, part 1.** The measure `ν_i` is invariant under the old edges, level `j` has the mass `N_j`, the trees with infinite marks have measure
zero, clopen sets have rational mass, and nonempty clopen sets have positive mass. -/
theorem proposition7_one : (∀ c, (p.nu i).map (Kind.turn c) = p.nu i) ∧ (∀ j, p.nu i {q | level (Kind.forget q) = j} = ENNReal.ofReal (p.mass j)) ∧
    p.nu i Kind.zset = 0 ∧ (∀ U, IsClopen U → IsRat (p.nu i U)) ∧ ∀ U, IsClopen U → U.Nonempty → 0 < p.nu i U := by
  refine ⟨fun c => Kind.lemma11 (p.base i) (base_turn c), fun j => ?_, Kind.marked_zset _, fun U hU => Kind.isRat_marked _ (fun V hV => isRat_base hV) hU,
    fun U hU hne => Kind.marked_pos _ (fun V hV h => base_pos hV h) hU hne⟩
  have hj : IsClopen {x : (p.kind i).T | level x = j} := (isClopen_discrete {j}).preimage (Kind.continuous_typ _)
  have h1 := congrArg (fun μ : Measure (p.kind i).T => μ {x | level x = j}) (Kind.map_forget (p.base i))
  simp only [Measure.map_apply Kind.continuous_forget.measurable hj.2.measurableSet] at h1
  exact h1.trans ((base_apply hj).trans (by rw [baseCharge_level]))

/-- The total mass is `N`, the sum of the masses of the levels. -/
theorem nu_univ : p.nu i univ = ENNReal.ofReal (∑ j, p.mass j : ℚ) := by
  have h1 : (univ : Set (p.kind i).H) = ⋃ j ∈ (Finset.univ : Finset (Fin (2 * p.m + 1))), {q | level (Kind.forget q) = j} := by ext q; simp
  have h2 : ∀ j, MeasurableSet {q : (p.kind i).H | level (Kind.forget q) = j} := fun j =>
    ((isClopen_discrete {j}).preimage ((Kind.continuous_typ (K := p.kind i) RWord.nil).comp Kind.continuous_forget)).2.measurableSet
  rw [h1, measure_biUnion_finset (fun j _ k _ hjk => disjoint_left.2 fun q (hj : level _ = j) (hk : level _ = k) => hjk (hj.symm.trans hk)) fun j _ => h2 j,
    Finset.sum_congr rfl fun j _ => proposition7_one.2.1 j, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => ?_]
  exact_mod_cast (levelMass_pos p.three_le j).le

/-- **Proposition 7, part 2.** The image of `ν_i` under `φ` is the measure on the unmarked trees. That measure is invariant, rational on clopen sets and
positive on nonempty ones. -/
theorem proposition7_two : (p.nu i).map Kind.forget = p.base i ∧ (∀ c, (p.base i).map ((p.spec i).fullTurn c) = p.base i) ∧
    (∀ U, IsClopen U → IsRat (p.base i U)) ∧ ∀ U, IsClopen U → U.Nonempty → 0 < p.base i U :=
  ⟨Kind.map_forget _, base_turn, fun _ hU => isRat_base hU, fun _ hU hne => base_pos hU hne⟩

/-- **Proposition 7, part 3.** The lift of a Borel set `V` of unmarked terminals of a cell to the slice `r` has the measure `χ(r) / d` times that of `V`. -/
theorem proposition7_three {c : Fin (p.d + 1)} {z : GBox p.g} {V : Set (p.kind i).T} (hV : MeasurableSet V) (hc : V ⊆ p.cell i c z) (r : ℤ) :
    p.nu i (Kind.lift V r) = ENNReal.ofReal (χ p.d r / p.d : ℚ) * p.base i V :=
  Kind.marked_lift _ hV (hc.trans (cell_subset c z)) r

/-- **Proposition 7, part 4.** The slice `r` of the cell `(c, z)` has the mass `π(c, z) χ(r)` in both forests. -/
theorem proposition7_four (c : Fin (p.d + 1)) (z : GBox p.g) (r : ℤ) : p.nu i (p.slice i c z r) = ENNReal.ofReal (p.prop c z * χ p.d r : ℚ) := by
  have hd : (p.d : ℚ) ≠ 0 := by have := p.three_le; exact_mod_cast (by omega : p.d ≠ 0)
  have h1 : (0 : ℚ) ≤ χ p.d r / p.d := div_nonneg (χ_pos (by have := p.three_le; omega) r).le (Nat.cast_nonneg _)
  rw [slice, proposition7_three (isClopen_cell c z).2.measurableSet subset_rfl, base_apply (isClopen_cell c z), baseCharge_cell,
    ← ENNReal.ofReal_mul (by exact_mod_cast h1), ← Rat.cast_mul]
  congr 2
  field_simp

/-- **Proposition 7, part 5.** For a clopen set `U` of marked terminals of a cell and all large `|r|`, the part of `U` in the slice `r` is the lift of the
set of unmarked trees that belong to `U` with infinite marks. -/
theorem proposition7_five {c : Fin (p.d + 1)} {z : GBox p.g} {U : Set (p.kind i).H} (hU : IsClopen U) (hc : U ⊆ p.theta i c z) :
    ∃ b : ℤ, ∀ r : ℤ, b < |r| → U ∩ p.slice i c z r = Kind.lift (Kind.inf ⁻¹' U) r := by
  obtain ⟨b, hb⟩ := Kind.exists_lift hU (hc.trans fun q hq => cell_subset c z hq)
  refine ⟨b, fun r hr => ?_⟩
  rw [← hb r hr]
  ext q
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc h.1, h.2⟩⟩

/-- The set of unmarked trees in part 5 is the image under `φ` of the part of `U` with infinite marks. -/
theorem inf_preimage (U : Set (p.kind i).H) : Kind.inf ⁻¹' U = Kind.forget '' (U ∩ Kind.zset) := by
  ext x
  constructor
  · intro hx; exact ⟨Kind.inf x, ⟨hx, Kind.inf_mem x⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hz⟩, rfl⟩
    change Kind.inf (Kind.forget q) ∈ U
    rwa [Kind.inf_forget hz]

end Par

end Paper11
