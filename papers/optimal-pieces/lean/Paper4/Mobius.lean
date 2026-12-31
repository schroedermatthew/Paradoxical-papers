import Paper4.RationalEnds
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Paper 4: integral Möbius maps (Section 14.1, Example)

The space is `ℚ ∪ {∞}` with the topology of the real projective line, here the one-point compactification of
`ℝ`. The group `PSL₂(ℤ)` acts by fractional linear maps.
-/

namespace Paper4

open Topology Filter Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups

/-! ### The space and the action -/

/-- The rational points of the real projective line, with `∞`. -/
def RationalLine : Type := Set.range (OnePoint.map ((↑) : ℚ → ℝ))

noncomputable instance : TopologicalSpace RationalLine := instTopologicalSpaceSubtype

/-- The point of the projective line. -/
def RationalLine.val (x : RationalLine) : OnePoint ℝ := Subtype.val x

theorem RationalLine.ext {x y : RationalLine} (h : x.val = y.val) : x = y := Subtype.ext h

theorem RationalLine.continuous_val : Continuous RationalLine.val := continuous_subtype_val

instance : Countable RationalLine := by
  haveI : Countable (OnePoint ℚ) := inferInstanceAs (Countable (Option ℚ))
  exact (Set.countable_range _).to_subtype

instance : Nonempty RationalLine := ⟨⟨∞, ∞, rfl⟩⟩

theorem RationalLine.cases (x : RationalLine) : x.val = ∞ ∨ ∃ q : ℚ, x.val = ((q : ℝ) : OnePoint ℝ) := by
  obtain ⟨_, y, rfl⟩ := x
  induction y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe q => exact Or.inr ⟨q, rfl⟩

theorem mapGL_smul_mem (g : SL(2, ℤ)) (x : RationalLine) :
    mapGL ℝ g • x.val ∈ Set.range (OnePoint.map ((↑) : ℚ → ℝ)) := by
  obtain ⟨_, y, rfl⟩ := x
  refine ⟨mapGL ℚ g • y, ?_⟩
  have h := OnePoint.map_smul (algebraMap ℚ ℝ) (mapGL ℚ g) y
  rw [Matrix.SpecialLinearGroup.map_mapGL] at h
  exact h

noncomputable instance : MulAction SL(2, ℤ) RationalLine where
  smul g x := ⟨mapGL ℝ g • x.val, mapGL_smul_mem g x⟩
  one_smul x := RationalLine.ext (by
    change mapGL ℝ 1 • x.val = x.val
    rw [map_one, one_smul])
  mul_smul g h x := RationalLine.ext (by
    change mapGL ℝ (g * h) • x.val = mapGL ℝ g • mapGL ℝ h • x.val
    rw [map_mul, mul_smul])

theorem val_smul (g : SL(2, ℤ)) (x : RationalLine) : (g • x).val = mapGL ℝ g • x.val := rfl

theorem mapGL_entry (g : SL(2, ℤ)) (i j : Fin 2) : (mapGL ℝ g : GL (Fin 2) ℝ) i j = ((g i j : ℤ) : ℝ) := by
  rw [mapGL_coe_matrix]
  rfl

/-- The fractional linear map at `∞`. -/
theorem smul_infty (g : SL(2, ℤ)) : mapGL ℝ g • (∞ : OnePoint ℝ) =
    if ((g 1 0 : ℤ) : ℝ) = 0 then ∞ else (((g 0 0 : ℤ) / (g 1 0 : ℤ) : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_infty_eq_ite, mapGL_entry, mapGL_entry]

/-- The fractional linear map at a real number. -/
theorem smul_coe (g : SL(2, ℤ)) (t : ℝ) : mapGL ℝ g • (t : OnePoint ℝ) =
    if ((g 1 0 : ℤ) : ℝ) * t + (g 1 1 : ℤ) = 0 then ∞ else
      ((((g 0 0 : ℤ) * t + (g 0 1 : ℤ)) / ((g 1 0 : ℤ) * t + (g 1 1 : ℤ)) : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_some_eq_ite, mapGL_entry, mapGL_entry, mapGL_entry, mapGL_entry]

/-- The matrices in the center act trivially. -/
theorem center_smul {g : SL(2, ℤ)} (hg : g ∈ Subgroup.center SL(2, ℤ)) (x : RationalLine) : g • x = x := by
  obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
  have hr0 : (r : ℝ) ≠ 0 := by
    rintro h0
    have h1 : r = 0 := by exact_mod_cast h0
    rw [h1] at hr
    norm_num at hr
  have e : ∀ i j, (g i j : ℤ) = if i = j then r else 0 := fun i j => by
    rw [← h, Matrix.scalar_apply, Matrix.diagonal_apply]
  refine RationalLine.ext ?_
  rw [val_smul]
  rcases x.cases with h1 | ⟨q, h1⟩
  · rw [h1, smul_infty, e]
    simp
  · rw [h1, smul_coe, e, e, e, e]
    simp [hr0]

/-- `PSL₂(ℤ)` as permutations of the rational points. -/
noncomputable def pslPerm : PSL(2, ℤ) →* Equiv.Perm RationalLine :=
  QuotientGroup.lift (Subgroup.center SL(2, ℤ)) (MulAction.toPermHom SL(2, ℤ) RationalLine) fun _ hg =>
    Equiv.ext fun x => center_smul hg x

/-- **The action of `PSL₂(ℤ)`** by fractional linear maps. -/
noncomputable instance : MulAction PSL(2, ℤ) RationalLine := MulAction.compHom _ pslPerm

/-- The class of a matrix in `PSL₂(ℤ)`. -/
def toPSL : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))

theorem toPSL_smul (g : SL(2, ℤ)) (x : RationalLine) : toPSL g • x = g • x := rfl

/-! ### The action is by homeomorphisms -/

theorem continuous_T : Continuous fun x : OnePoint ℝ => mapGL ℝ ModularGroup.T • x := by
  have h : (fun x : OnePoint ℝ => mapGL ℝ ModularGroup.T • x) = OnePoint.map fun t : ℝ => t + 1 := by
    funext x
    induction x using OnePoint.rec with
    | infty =>
      rw [smul_infty]
      simp [ModularGroup.T]
    | coe t =>
      rw [smul_coe]
      simp [ModularGroup.T]
  rw [h]
  refine OnePoint.continuous_map (continuous_id.add continuous_const) ?_
  rw [coclosedCompact_eq_cocompact]
  exact (Homeomorph.addRight (1 : ℝ)).isClosedEmbedding.tendsto_cocompact

theorem S_smul_coe {t : ℝ} (ht : t ≠ 0) :
    mapGL ℝ ModularGroup.S • (t : OnePoint ℝ) = ((-t⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [smul_coe]
  simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [if_neg (by simpa using ht)]
  congr 1
  push_cast
  rw [zero_mul, zero_add, one_mul, add_zero, neg_div, one_div]

theorem continuous_S : Continuous fun x : OnePoint ℝ => mapGL ℝ ModularGroup.S • x := by
  have h0 : mapGL ℝ ModularGroup.S • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [smul_infty]
    simp [ModularGroup.S]
  have h1 : mapGL ℝ ModularGroup.S • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
    rw [smul_coe]
    simp [ModularGroup.S]
  have hco : coclosedCompact ℝ = Bornology.cobounded ℝ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  rw [OnePoint.continuous_iff]
  constructor
  · rw [h0, hco]
    have h2 : Tendsto (fun t : ℝ => ((-t⁻¹ : ℝ) : OnePoint ℝ)) (Bornology.cobounded ℝ)
        (𝓝 ((0 : ℝ) : OnePoint ℝ)) := by
      refine (OnePoint.continuous_coe.tendsto 0).comp ?_
      have h3 := (tendsto_inv₀_cobounded (α := ℝ)).neg
      rwa [neg_zero] at h3
    refine h2.congr' ?_
    have h4 : ∀ᶠ t : ℝ in Bornology.cobounded ℝ, t ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [h4] with t ht
    exact (S_smul_coe ht).symm
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [continuousAt_iff_punctured_nhds, h1]
      have h2 : Tendsto (fun t : ℝ => ((-t⁻¹ : ℝ) : OnePoint ℝ)) (𝓝[≠] 0) (𝓝 ∞) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [hco]
        exact tendsto_neg_cobounded.comp tendsto_inv₀_nhdsNE_zero
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (S_smul_coe ht).symm
    · have h2 : ContinuousAt (fun t : ℝ => ((-t⁻¹ : ℝ) : OnePoint ℝ)) t :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ ht).neg
      refine h2.congr ?_
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact (S_smul_coe hu).symm

theorem continuous_sl2 (g : SL(2, ℤ)) : Continuous fun x : OnePoint ℝ => mapGL ℝ g • x := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact continuous_S
    · exact continuous_T
  | one =>
    simp only [map_one, one_smul]
    exact continuous_id
  | mul g h _ _ hg hh =>
    simp only [map_mul, mul_smul]
    exact hg.comp hh
  | inv g _ hg =>
    have h1 := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := MulAction.toPerm (mapGL ℝ g)) hg
    simp only [map_inv]
    exact h1

instance : ContinuousConstSMul PSL(2, ℤ) RationalLine := ⟨fun g => by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
  exact ((continuous_sl2 g).comp continuous_subtype_val).subtype_mk _⟩

/-! ### The four intervals -/

/-- The points of `ℚ` at distance less than `r` from `c`. -/
def interval (c r : ℝ) : Set RationalLine := {x | ∃ t : ℝ, x.val = t ∧ |t - c| < r}

theorem isClopen_interval {c r : ℝ} (h : ∀ q : ℚ, |(q : ℝ) - c| ≠ r) : IsClopen (interval c r) := by
  constructor
  · have h1 : interval c r = RationalLine.val ⁻¹' ((↑) '' Metric.closedBall c r : Set (OnePoint ℝ)) := by
      ext x
      constructor
      · rintro ⟨t, ht, h2⟩
        exact ⟨t, by rw [Metric.mem_closedBall, Real.dist_eq]; exact h2.le, ht.symm⟩
      · rintro ⟨t, h2, ht⟩
        rw [Metric.mem_closedBall, Real.dist_eq] at h2
        refine ⟨t, ht.symm, lt_of_le_of_ne h2 ?_⟩
        rcases x.cases with h3 | ⟨q, h3⟩
        · rw [h3] at ht
          exact absurd ht (OnePoint.coe_ne_infty t)
        · rw [h3] at ht
          rw [OnePoint.coe_injective ht]
          exact h q
    rw [h1]
    exact ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed.preimage
      RationalLine.continuous_val
  · have h1 : interval c r = RationalLine.val ⁻¹' ((↑) '' Metric.ball c r : Set (OnePoint ℝ)) := by
      ext x
      constructor
      · rintro ⟨t, ht, h2⟩
        exact ⟨t, by rw [Metric.mem_ball, Real.dist_eq]; exact h2, ht.symm⟩
      · rintro ⟨t, h2, ht⟩
        rw [Metric.mem_ball, Real.dist_eq] at h2
        exact ⟨t, ht.symm, h2⟩
    rw [h1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage RationalLine.continuous_val

theorem mem_interval {x : RationalLine} {t : ℝ} (h : x.val = t) {c r : ℝ} : x ∈ interval c r ↔ |t - c| < r :=
  ⟨fun ⟨u, hu, h1⟩ => by rwa [OnePoint.coe_injective (h.symm.trans hu)], fun h1 => ⟨t, h, h1⟩⟩

theorem infty_notMem_interval {x : RationalLine} (h : x.val = ∞) {c r : ℝ} : x ∉ interval c r := by
  rintro ⟨t, ht, _⟩
  exact OnePoint.coe_ne_infty t (ht.symm.trans h)

/-- The reciprocal exchanges distances less than `ρ'` with distances greater than `ρ`, if `ρ ρ' = 1 / 4`. -/
theorem flip_lt {u ρ ρ' : ℝ} (hu : u ≠ 0) (h : ρ * ρ' = 1 / 4) (hρ' : 0 < ρ') :
    |1 / (4 * u)| < ρ' ↔ ρ < |u| := by
  have h1 : 0 < |u| := abs_pos.2 hu
  rw [abs_div, abs_mul, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_lt_iff₀ (by positivity)]
  constructor
  · intro h2
    by_contra h3
    push Not at h3
    nlinarith
  · intro h2
    nlinarith

/-! ### The two maps -/

/-- A matrix with the entries `p, q` and `s, u` in the first and second row. -/
def matrixPSL (p q s u : ℤ) (h : p * u - q * s = 1) : SL(2, ℤ) :=
  ⟨!![p, q; s, u], by rw [Matrix.det_fin_two_of]; exact h⟩

/-- The matrix of the map `a z = z + 2`. -/
def matA : SL(2, ℤ) := matrixPSL 1 2 0 1 (by norm_num)

/-- The matrix of the map `b z = z / (2 z + 1)`. -/
def matB : SL(2, ℤ) := matrixPSL 1 0 2 1 (by norm_num)

theorem matrixPSL_coe {p q s u : ℤ} (h : p * u - q * s = 1) {t : ℝ} (ht : (s : ℝ) * t + u ≠ 0) :
    mapGL ℝ (matrixPSL p q s u h) • (t : OnePoint ℝ) = (((p * t + q) / (s * t + u) : ℝ) : OnePoint ℝ) := by
  rw [smul_coe]
  exact if_neg ht

theorem matrixPSL_pole {p q s u : ℤ} (h : p * u - q * s = 1) {t : ℝ} (ht : (s : ℝ) * t + u = 0) :
    mapGL ℝ (matrixPSL p q s u h) • (t : OnePoint ℝ) = ∞ := by
  rw [smul_coe]
  exact if_pos ht

theorem matrixPSL_infty {p q s u : ℤ} (h : p * u - q * s = 1) (hs : (s : ℝ) ≠ 0) :
    mapGL ℝ (matrixPSL p q s u h) • (∞ : OnePoint ℝ) = ((p / s : ℝ) : OnePoint ℝ) := by
  rw [smul_infty]
  exact if_neg hs

theorem matA_coe (t : ℝ) : mapGL ℝ matA • (t : OnePoint ℝ) = ((t + 2 : ℝ) : OnePoint ℝ) := by
  rw [matA, matrixPSL_coe _ (by norm_num)]
  norm_num

theorem matB_coe {t : ℝ} (ht : 2 * t + 1 ≠ 0) : mapGL ℝ matB • (t : OnePoint ℝ) = ((t / (2 * t + 1) : ℝ) : OnePoint ℝ) := by
  rw [matB, matrixPSL_coe _ (by push_cast; exact ht)]
  norm_num

theorem matA_mul_matB : matA * matB = matrixPSL 5 2 2 1 (by norm_num) := Subtype.ext (by
  change !![(1 : ℤ), 2; 0, 1] * !![(1 : ℤ), 0; 2, 1] = !![(5 : ℤ), 2; 2, 1]
  rw [Matrix.mul_fin_two]
  norm_num)

theorem matB_mul_matA : matB * matA = matrixPSL 1 2 2 5 (by norm_num) := Subtype.ext (by
  change !![(1 : ℤ), 0; 2, 1] * !![(1 : ℤ), 2; 0, 1] = !![(1 : ℤ), 2; 2, 5]
  rw [Matrix.mul_fin_two]
  norm_num)

/-- The point `p` is the pole of the map `z ↦ c - 1 / (4 (z - p))`. The value at the pole is `∞` and the value at `∞` is `c`, as the
conventions `1 / 0 = ∞` and `1 / ∞ = 0` say. -/
structure IsReciprocal (g : SL(2, ℤ)) (c p : ℝ) : Prop where
  infty : mapGL ℝ g • (∞ : OnePoint ℝ) = (c : OnePoint ℝ)
  pole : mapGL ℝ g • (p : OnePoint ℝ) = ∞
  coe : ∀ t : ℝ, t ≠ p → mapGL ℝ g • (t : OnePoint ℝ) = ((c - 1 / (4 * (t - p)) : ℝ) : OnePoint ℝ)

theorem reciprocal_ab {t : ℝ} (h : 2 * t + 1 ≠ 0) : (5 * t + 2) / (2 * t + 1) = 5 / 2 - 1 / (4 * (t - -1 / 2)) := by
  obtain ⟨w, rfl⟩ : ∃ w, t = (w - 1) / 2 := ⟨2 * t + 1, by ring⟩
  have h1 : 2 * ((w - 1) / 2) + 1 = w := by ring
  have h2 : 4 * ((w - 1) / 2 - -1 / 2) = 2 * w := by ring
  rw [h1] at h ⊢
  rw [h2]
  field_simp
  ring

theorem reciprocal_ba {t : ℝ} (h : 2 * t + 5 ≠ 0) : (1 * t + 2) / (2 * t + 5) = 1 / 2 - 1 / (4 * (t - -5 / 2)) := by
  obtain ⟨w, rfl⟩ : ∃ w, t = (w - 5) / 2 := ⟨2 * t + 5, by ring⟩
  have h1 : 2 * ((w - 5) / 2) + 5 = w := by ring
  have h2 : 4 * ((w - 5) / 2 - -5 / 2) = 2 * w := by ring
  rw [h1] at h ⊢
  rw [h2]
  field_simp
  ring

/-- **The first formula**, `ab z = 5/2 - 1 / (4 (z + 1/2))`. -/
theorem isReciprocal_ab : IsReciprocal (matA * matB) (5 / 2) (-1 / 2) := by
  rw [matA_mul_matB]
  refine ⟨?_, matrixPSL_pole _ (by norm_num), fun t ht => ?_⟩
  · rw [matrixPSL_infty _ (by norm_num)]
    norm_num
  · have h1 : 2 * t + 1 ≠ 0 := fun h => ht (by linarith)
    rw [matrixPSL_coe _ (by push_cast; exact h1), ← reciprocal_ab h1]
    push_cast
    rfl

/-- **The second formula**, `ba z = 1/2 - 1 / (4 (z + 5/2))`. -/
theorem isReciprocal_ba : IsReciprocal (matB * matA) (1 / 2) (-5 / 2) := by
  rw [matB_mul_matA]
  refine ⟨?_, matrixPSL_pole _ (by norm_num), fun t ht => ?_⟩
  · rw [matrixPSL_infty _ (by norm_num)]
    norm_num
  · have h1 : 2 * t + 5 ≠ 0 := fun h => ht (by linarith)
    rw [matrixPSL_coe _ (by push_cast; exact h1), ← reciprocal_ba h1]
    push_cast
    rfl

/-- **The exchange of the two radii.** Such a map sends the points at distance less than `ρ'` from the pole, and only these, to points
that are not at distance less than `ρ` from `c`, if `ρ ρ' = 1 / 4` and no rational point has the distance `ρ'` from the pole. -/
theorem IsReciprocal.mem_iff {g : SL(2, ℤ)} {c p ρ ρ' : ℝ} (h : IsReciprocal g c p) (hprod : ρ' * ρ = 1 / 4) (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hirr : ∀ q : ℚ, |(q : ℝ) - p| ≠ ρ') (z : RationalLine) : g • z ∈ interval c ρ ↔ z ∉ interval p ρ' := by
  rcases z.cases with h1 | ⟨q, h1⟩
  · refine iff_of_true ⟨c, ?_, by rwa [sub_self, abs_zero]⟩ (infty_notMem_interval h1)
    rw [val_smul, h1, h.infty]
  · by_cases h2 : (q : ℝ) = p
    · refine iff_of_false (infty_notMem_interval ?_) (not_not.2 ((mem_interval h1).2 (by rwa [h2, sub_self, abs_zero])))
      rw [val_smul, h1, h2, h.pole]
    · have h3 : (g • z).val = ((c - 1 / (4 * ((q : ℝ) - p)) : ℝ) : OnePoint ℝ) := by rw [val_smul, h1, h.coe _ h2]
      have e : c - 1 / (4 * ((q : ℝ) - p)) - c = -(1 / (4 * ((q : ℝ) - p))) := by ring
      rw [mem_interval h3, mem_interval h1, e, abs_neg, flip_lt (sub_ne_zero.2 h2) hprod hρ, not_lt]
      exact ⟨le_of_lt, fun h4 => lt_of_le_of_ne h4 (hirr q).symm⟩

/-- **The example.** For the action of `PSL₂(ℤ)` on `ℚ ∪ {∞}` by fractional linear maps, `p_m = 2 m` for every
`m ≥ 2`. The four sets are intervals around `5/2`, `-1/2`, `1/2` and `-5/2`, and the motions are `ab` and `ba` for
`a z = z + 2` and `b z = z / (2 z + 1)`. -/
theorem mobius_example {m : ℕ} (hm : 2 ≤ m) :
    minPieces PSL(2, ℤ) (Set.univ : Set RationalLine) IsClopen m = (2 * m : ℕ) := by
  have h3 : HasTwoPairs PSL(2, ℤ) RationalLine := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs1 : (1.4 : ℝ) < Real.sqrt 2 := by nlinarith
    have hs2 : Real.sqrt 2 < 1.5 := by nlinarith
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (Real.sqrt 2 + 1) / 2 := ⟨_, rfl⟩
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = (Real.sqrt 2 - 1) / 2 := ⟨_, rfl⟩
    have hprod : ρ * ρ' = 1 / 4 := by rw [hρ, hρ']; nlinarith
    have hpos : 0 < ρ := by rw [hρ]; linarith
    have hpos' : 0 < ρ' := by rw [hρ']; linarith
    -- the radii are irrational
    have hirr : ∀ q : ℚ, (q : ℝ) ≠ ρ := fun q h =>
      irrational_sqrt_two ⟨2 * q - 1, by push_cast; rw [h, hρ]; ring⟩
    have hirr' : ∀ q : ℚ, (q : ℝ) ≠ ρ' := fun q h =>
      irrational_sqrt_two ⟨2 * q + 1, by push_cast; rw [h, hρ']; ring⟩
    have hq : ∀ (c : ℚ) (q : ℚ), |(q : ℝ) - c| ≠ ρ ∧ |(q : ℝ) - c| ≠ ρ' := fun c q => by
      have h1 := hirr |q - c|
      have h2 := hirr' |q - c|
      push_cast at h1 h2
      exact ⟨h1, h2⟩
    -- the two partitions
    have key1 : ∀ y : RationalLine, y ∈ interval (5 / 2) ρ ↔ (matA * matB)⁻¹ • y ∉ interval (-1 / 2) ρ' := fun y => by
      have h1 := isReciprocal_ab.mem_iff (by rw [mul_comm]; exact hprod) hpos hpos' (fun q => by simpa using (hq (-1 / 2) q).2)
        ((matA * matB)⁻¹ • y)
      rwa [smul_inv_smul] at h1
    have key2 : ∀ y : RationalLine, y ∈ interval (1 / 2) ρ' ↔ (matB * matA)⁻¹ • y ∉ interval (-5 / 2) ρ := fun y => by
      have h1 := isReciprocal_ba.mem_iff hprod hpos' hpos (fun q => by simpa using (hq (-5 / 2) q).1) ((matB * matA)⁻¹ • y)
      rwa [smul_inv_smul] at h1
    let F : Bool × Bool → Set RationalLine := fun i => match i with
      | (true, true) => interval (5 / 2) ρ
      | (true, false) => interval (-1 / 2) ρ'
      | (false, true) => interval (1 / 2) ρ'
      | (false, false) => interval (-5 / 2) ρ
    refine hasTwoPairs_iff.2 ⟨fun t => cond t (toPSL (matA * matB)) (toPSL (matB * matA)), F,
      isPacking_of_pairs (g := fun t => cond t (toPSL (matA * matB)) (toPSL (matB * matA))) ?_ ?_, ?_⟩
    · -- the intervals are disjoint
      have hd : ∀ {c c' r r' : ℝ} {x : RationalLine}, r + r' ≤ |c - c'| → x ∈ interval c r →
          x ∈ interval c' r' → False := by
        rintro c c' r r' x h ⟨t, ht, h1⟩ ⟨t', ht', h2⟩
        have h3 : t' = t := OnePoint.coe_injective (ht'.symm.trans ht)
        rw [h3, abs_sub_comm] at h2
        have h4 : |c - c'| ≤ |t - c| + |c' - t| := by
          have h5 : c - c' = -((t - c) + (c' - t)) := by ring
          rw [h5, abs_neg]
          exact abs_add_le _ _
        linarith
      rintro x ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h1 h2 <;>
        first
          | rfl
          | exact (hd (by rw [hρ, hρ', abs_of_neg (by norm_num)]; linarith) h1 h2).elim
          | exact (hd (by rw [hρ, hρ', abs_of_pos (by norm_num)]; linarith) h1 h2).elim
          | exact (hd (by rw [hρ, abs_of_neg (by norm_num)]; linarith) h1 h2).elim
          | exact (hd (by rw [hρ, abs_of_pos (by norm_num)]; linarith) h1 h2).elim
          | exact (hd (by rw [hρ', abs_of_neg (by norm_num)]; linarith) h1 h2).elim
          | exact (hd (by rw [hρ', abs_of_pos (by norm_num)]; linarith) h1 h2).elim
    · rintro (_ | _) y
      · change y ∈ interval (1 / 2) ρ' ↔ (toPSL (matB * matA))⁻¹ • y ∉ interval (-5 / 2) ρ
        rw [← map_inv, toPSL_smul]
        exact key2 y
      · change y ∈ interval (5 / 2) ρ ↔ (toPSL (matA * matB))⁻¹ • y ∉ interval (-1 / 2) ρ'
        rw [← map_inv, toPSL_smul]
        exact key1 y
    · rintro ⟨_ | _, _ | _⟩
      · exact isClopen_interval fun q => by simpa using (hq (-5 / 2) q).1
      · exact isClopen_interval fun q => by simpa using (hq (1 / 2) q).2
      · exact isClopen_interval fun q => by simpa using (hq (-1 / 2) q).2
      · exact isClopen_interval fun q => by simpa using (hq (5 / 2) q).1
  have h4 : ∀ m ≥ 2, minPieces PSL(2, ℤ) (Set.univ : Set RationalLine) IsClopen m = (2 * m : ℕ) :=
    ((proposition22 (Γ := PSL(2, ℤ)) (X := RationalLine)).out 3 2).1 h3
  exact h4 m hm

end Paper4
