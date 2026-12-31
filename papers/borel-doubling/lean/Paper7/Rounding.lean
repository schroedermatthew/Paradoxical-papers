import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.DisjointCover

/-!
# Paper 7, §2.2. Rounding a continuous flow

The two constructions share the error estimate, compactness argument and
global bound. For clopen rounding the open sets of permitted integers admit
a finite disjoint clopen refinement. This gives the paper's pointwise error
bound directly.
-/

open TopologicalSpace Set

namespace Paper7.Flow

variable {G X : Type} [Group G] [TopologicalSpace X] [CompactSpace X]

private theorem floor_error {r : ℝ} (hr : 0 ≤ r) : |(⌊r⌋₊ : ℝ) - r| < 1 := by
  have := Nat.floor_le hr
  have := Nat.lt_floor_add_one r
  rw [abs_lt]
  constructor <;> linarith

/-- On a compact zero-dimensional space a nonnegative continuous function
admits a locally constant natural-number approximation with error below one. -/
theorem clopen_approx [ZeroDimensionalSpace X] (f : X → ℝ)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    ∃ a : X → ℕ, IsLocallyConstant a ∧ ∀ x, |(a x : ℝ) - f x| < 1 := by
  let U := fun k : ℕ => {x | |(k : ℝ) - f x| < 1}
  have ho (k : ℕ) : IsOpen (U k) :=
    isOpen_lt (continuous_const.sub hc).abs continuous_const
  have hcover : (⋃ k, U k) = univ := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊f x⌋₊, floor_error (hn x)⟩
  obtain ⟨n, W, hW, hw, hd⟩ :=
    (IsOpenCover.of_sets ho hcover).exists_finite_nonempty_disjoint_clopen_cover
  choose label hlabel using fun i : Fin n => (hW i).2
  choose cell hcell using fun x : X => mem_iUnion.mp (hw (mem_univ x))
  refine ⟨fun x => label (cell x), ?_, fun x => hlabel _ (hcell x)⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨_, (W (cell x)).isOpen, hcell x, ?_⟩
  intro y hy
  apply congrArg label
  by_contra hne
  exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hne)) (hcell y) hy

variable [MulAction G X] [ContinuousConstSMul G X] [Nonempty X]
    {m : ℕ} (s : Fin m → G) (u : Fin m → C(X, ℝ))

/-- Compactness supplies one integer scale for all vertices and all labels. -/
theorem rounding_scale (hp : ∀ x, 0 < ∑ i, (u i x - u i ((s i)⁻¹ • x))) :
    ∃ N : ℕ, ∀ x, 2 * (m : ℝ) < N * ∑ i, (u i x - u i ((s i)⁻¹ • x)) := by
  let D := fun x => ∑ i, (u i x - u i ((s i)⁻¹ • x))
  have hc : Continuous D := continuous_finsetSum _ fun i _ =>
    (u i).continuous.sub ((u i).continuous.comp (continuous_const_smul _))
  obtain ⟨z, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (m : ℝ) / D z)
  refine ⟨N, fun x => ?_⟩
  exact ((div_lt_iff₀ (hp z)).mp hN).trans_le
    (mul_le_mul_of_nonneg_left (hmin (mem_univ x)) (Nat.cast_nonneg N))

omit [CompactSpace X] [ContinuousConstSMul G X] [Nonempty X] in
/-- Each label costs at most two units of divergence, one at each end. -/
theorem rounded_surplus {N : ℕ} (a : Fin m → X → ℕ)
    (err : ∀ i x, |(a i x : ℝ) - N * u i x| < 1)
    (x : X) (hx : 2 * (m : ℝ) < N * ∑ i, (u i x - u i ((s i)⁻¹ • x))) :
    (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x := by
  have one (i : Fin m) :
      (N : ℝ) * (u i x - u i ((s i)⁻¹ • x)) ≤
        ((a i x : ℝ) - a i ((s i)⁻¹ • x)) + 2 := by
    have h₁ := (abs_lt.mp (err i x)).1
    have h₂ := (abs_lt.mp (err i ((s i)⁻¹ • x))).2
    linarith
  rw [Finset.mul_sum] at hx
  have hsum := hx.trans_le (Finset.sum_le_sum (fun i _ => one i))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hreal : (∑ i, (a i ((s i)⁻¹ • x) : ℝ)) < ∑ i, (a i x : ℝ) := by linarith
  exact_mod_cast hreal

private theorem round_with (P : (X → ℕ) → Prop)
    (approx : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      ∃ a : X → ℕ, P a ∧ ∀ x, |(a x : ℝ) - f x| < 1)
    (hu : ∀ i x, 0 ≤ u i x)
    (hp : ∀ x, 0 < ∑ i, (u i x - u i ((s i)⁻¹ • x))) :
    ∃ a : Fin m → X → ℕ, (∀ i, P (a i)) ∧ (∃ B, ∀ i x, a i x ≤ B) ∧
      ∀ x, (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x := by
  obtain ⟨N, hN⟩ := rounding_scale s u hp
  let f := fun i x => (N : ℝ) * u i x
  have hc (i) : Continuous (f i) := continuous_const.mul (u i).continuous
  choose a ha err using fun i =>
    approx (f i) (hc i) (fun x => mul_nonneg (Nat.cast_nonneg N) (hu i x))
  refine ⟨a, ha, ?_, fun x => rounded_surplus s u a err x (hN x)⟩
  have bound (i) : ∃ b : ℕ, ∀ x, a i x ≤ b := by
    obtain ⟨z, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc i).continuousOn
    obtain ⟨b, hb⟩ := exists_nat_gt (f i z + 1)
    refine ⟨b, fun x => ?_⟩
    have h₁ := (abs_lt.mp (err i x)).2
    have h₂ : f i x ≤ f i z := hmax (mem_univ x)
    have hreal : (a i x : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast hreal
  choose b hb using bound
  obtain ⟨B, hB⟩ := Finite.bddAbove_range b
  exact ⟨B, fun i x => (hb i x).trans (hB (mem_range_self i))⟩

/-- §2.2. Integer Borel arrows with more departures than arrivals. -/
theorem round_measurable [MeasurableSpace X] [BorelSpace X]
    (hu : ∀ i x, 0 ≤ u i x)
    (hp : ∀ x, 0 < ∑ i, (u i x - u i ((s i)⁻¹ • x))) :
    ∃ a : Fin m → X → ℕ, (∀ i, Measurable (a i)) ∧ (∃ B, ∀ i x, a i x ≤ B) ∧
      ∀ x, (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x := by
  refine round_with s u Measurable ?_ hu hp
  intro f hf hn
  exact ⟨fun x => ⌊f x⌋₊, hf.measurable.nat_floor, fun x => floor_error (hn x)⟩

/-- §2.2. Integer clopen arrows with more departures than arrivals. -/
theorem round_locallyConstant [ZeroDimensionalSpace X]
    (hu : ∀ i x, 0 ≤ u i x)
    (hp : ∀ x, 0 < ∑ i, (u i x - u i ((s i)⁻¹ • x))) :
    ∃ a : Fin m → X → ℕ, (∀ i, IsLocallyConstant (a i)) ∧ (∃ B, ∀ i x, a i x ≤ B) ∧
      ∀ x, (∑ i, a i ((s i)⁻¹ • x)) < ∑ i, a i x :=
  round_with s u IsLocallyConstant clopen_approx hu hp

end Paper7.Flow
