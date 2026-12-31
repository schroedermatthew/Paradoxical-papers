import Paper10.Laplacian

/-!
# Paper 10: distance layers and decaying test functions (Section 9.1)

`near G U n` is the set of points at distance at most `n` from `U`, and `layer G U j` is the set at distance `j`. In a regular graph of
degree `d` the measure of the layers grows at most by the factor `d - 1`. The test function `decay` takes given values `h` on `U`, the
value `v t ^ j` on the layer `j` for `1 ≤ j ≤ J`, and zero elsewhere. `gap_le_of_test` is the limit argument of Proposition 11: if such
functions exist for arbitrarily small sets `U`, then the spectral gap is at most `(1 - t) (d - 1 - 1 / t)`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {U : Set X} {x y : X} {i j n J d : ℕ}

/-- The points at distance at most `n` from `U`. -/
def near (G : SimpleGraph X) (U : Set X) : ℕ → Set X
  | 0 => U
  | n + 1 => near G U n ∪ {x | ∃ y ∈ near G U n, G.Adj x y}

/-- The points at distance `j` from `U`. -/
def layer (G : SimpleGraph X) (U : Set X) : ℕ → Set X
  | 0 => U
  | j + 1 => near G U (j + 1) \ near G U j

theorem near_mono (h : i ≤ j) : near G U i ⊆ near G U j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

theorem layer_subset : layer G U j ⊆ near G U j := by
  cases j with
  | zero => exact Subset.rfl
  | succ j => exact sdiff_subset

/-- Every point near `U` lies in one of the layers. -/
theorem exists_layer (h : x ∈ near G U n) : ∃ j ≤ n, x ∈ layer G U j := by
  induction n with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ n ih =>
    by_cases hx : x ∈ near G U n
    · obtain ⟨j, hj, h1⟩ := ih hx; exact ⟨j, by omega, h1⟩
    · exact ⟨n + 1, le_rfl, h, hx⟩

theorem layer_unique (hi : x ∈ layer G U i) (hj : x ∈ layer G U j) : i = j := by
  have h1 : ∀ {i j : ℕ}, x ∈ layer G U i → x ∈ layer G U j → ¬i < j := by
    intro i j hi hj hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact hj.2 (near_mono (by omega) (layer_subset hi))
  exact le_antisymm (not_lt.1 (h1 hj hi)) (not_lt.1 (h1 hi hj))

/-- A point of a layer other than `U` has a neighbor in the preceding layer. -/
theorem exists_inward (hx : x ∈ layer G U (j + 1)) : ∃ y ∈ layer G U j, G.Adj x y := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨y, hy, e⟩ := h1.resolve_left h2
  refine ⟨y, ?_, e⟩
  cases j with
  | zero => exact hy
  | succ j => exact ⟨hy, fun h => h2 (.inr ⟨y, h, e⟩)⟩

/-- Neighbors lie in neighboring layers. -/
theorem near_of_adj (hx : x ∈ near G U n) (e : G.Adj x y) : y ∈ near G U (n + 1) := .inr ⟨x, hx, e.symm⟩

theorem layer_adj (hx : x ∈ layer G U i) (hy : y ∈ layer G U j) (e : G.Adj x y) : j ≤ i + 1 := by
  obtain ⟨k, hk, h1⟩ := exists_layer (near_of_adj (layer_subset hx) e)
  rw [layer_unique hy h1]; exact hk

section Measure

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} (hG : R.IsGraph G) (hU : MeasurableSet U)
include hG hU

theorem measurableSet_near : MeasurableSet (near G U n) := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    have h : {x | ∃ y ∈ near G U n, G.Adj x y} = {x | ∃ y, R.r x y ∧ (y ∈ near G U n ∧ G.Adj x y)} := by
      ext x; exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, hG.rel h2, h1, h2⟩, fun ⟨y, _, h⟩ => ⟨y, h⟩⟩
    rw [near, h]
    exact ih.union (R.measurable_exists measurable_id ((ih.mem.comp measurable_snd).and hG.measurable)).setOf

theorem measurableSet_layer : MeasurableSet (layer G U j) := by
  cases j with
  | zero => exact hU
  | succ j => exact (measurableSet_near hG hU).diff (measurableSet_near hG hU)

variable [MeasurableEq X]

/-- The first layer has at most the edge measure of the cut between `U` and its complement. -/
theorem measure_layer_one : μ (layer G U 1) ≤ cut μ G U Uᶜ := by
  have h1 : μ (layer G U 1) ≤ cut μ G (layer G U 1) U := by
    rw [cut, ← setLIntegral_one]
    refine setLIntegral_mono' (measurableSet_layer hG hU) fun x hx => ?_
    obtain ⟨y, hy, e⟩ := exists_inward hx
    have : (1 : ℕ∞) ≤ (G.neighborSet x ∩ U).encard := one_le_encard_iff_nonempty.2 ⟨y, e, hy⟩
    exact_mod_cast ENat.toENNReal_le.2 this
  rw [cut_symm hG (measurableSet_layer hG hU) hU] at h1
  refine h1.trans (lintegral_mono fun x => ENat.toENNReal_le.2 (encard_le_encard fun y hy => ⟨hy.1, hy.2.2⟩))

/-- A point of a layer other than `U` has at most `d - 1` outward neighbors. So the measure of the layers grows at most by the factor
`d - 1`. -/
theorem measure_layer_succ (hreg : ∀ x, deg G x = d) : μ (layer G U (j + 2)) ≤ (d - 1 : ℕ) * μ (layer G U (j + 1)) := by
  have h1 : μ (layer G U (j + 2)) ≤ cut μ G (layer G U (j + 2)) (layer G U (j + 1)) := by
    rw [cut, ← setLIntegral_one]
    refine setLIntegral_mono' (measurableSet_layer hG hU) fun x hx => ?_
    obtain ⟨y, hy, e⟩ := exists_inward hx
    have : (1 : ℕ∞) ≤ (G.neighborSet x ∩ layer G U (j + 1)).encard := one_le_encard_iff_nonempty.2 ⟨y, e, hy⟩
    exact_mod_cast ENat.toENNReal_le.2 this
  rw [cut_symm hG (measurableSet_layer hG hU) (measurableSet_layer hG hU)] at h1
  refine h1.trans ?_
  rw [cut, ← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_layer hG hU) fun x hx => ?_
  obtain ⟨y, hy, e⟩ := exists_inward hx
  have h2 : (G.neighborSet x ∩ layer G U (j + 2)).ncard ≤ d - 1 := by
    have h3 : insert y (G.neighborSet x ∩ layer G U (j + 2)) ⊆ G.neighborSet x :=
      insert_subset e inter_subset_left
    have h4 := ncard_le_ncard h3 (hG.finite x)
    rw [ncard_insert_of_notMem (fun h => by have := layer_unique hy h.2; omega) ((hG.finite x).subset inter_subset_left)] at h4
    have h5 : (G.neighborSet x).ncard = d := hreg x
    omega
  rw [← ((hG.finite x).subset inter_subset_left).cast_ncard_eq]
  exact_mod_cast h2

/-- The measure of the layer `j + 1` is at most `(d - 1) ^ j` times the edge measure of the cut between `U` and its complement. -/
theorem measure_layer_le (hreg : ∀ x, deg G x = d) (j : ℕ) : μ (layer G U (j + 1)) ≤ ((d - 1 : ℕ) : ℝ≥0∞) ^ j * cut μ G U Uᶜ := by
  induction j with
  | zero => rw [pow_zero, one_mul]; exact measure_layer_one hG hU
  | succ j ih =>
    refine (measure_layer_succ hG hU hreg).trans ?_
    rw [pow_succ', mul_assoc]
    gcongr

end Measure

end Paper10
