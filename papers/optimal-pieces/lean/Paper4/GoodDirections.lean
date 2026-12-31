import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Paper 4: directions in which the translation helps (statement (13))

Let `b` be a rotation of a finite-dimensional Euclidean space, and let `v` be a vector whose images under the powers of `b`
span the orthogonal complement of the axis of `b`. Then there are `L` and `κ > 0` such that for every `y` one of the points
`y, b y, …, b^(L-1) y` has inner product at least `κ ‖b y - y‖` with `v`.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pow_succ_apply (b : V ≃ₗᵢ[ℝ] V) (i : ℕ) (y : V) : (b ^ (i + 1)) y = (b ^ i) (b y) := by
  rw [pow_succ]
  rfl

theorem pow_add_apply (b : V ≃ₗᵢ[ℝ] V) (i j : ℕ) (y : V) : (b ^ (i + j)) y = (b ^ i) ((b ^ j) y) := by
  rw [pow_add]
  rfl

/-- The axis of a rotation. -/
def axisOf (b : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V where
  carrier := {x | b x = x}
  add_mem' := fun {x y} hx hy => by
    change b (x + y) = x + y
    rw [map_add, show b x = x from hx, show b y = y from hy]
  zero_mem' := map_zero b
  smul_mem' := fun c x hx => by
    change b (c • x) = c • x
    rw [map_smul, show b x = x from hx]

theorem mem_axisOf {b : V ≃ₗᵢ[ℝ] V} {x : V} : x ∈ axisOf b ↔ b x = x := Iff.rfl

theorem mem_axisOf_orthogonal {b : V ≃ₗᵢ[ℝ] V} {x : V} : x ∈ (axisOf b)ᗮ ↔ ∀ y, b y = y → ⟪x, y⟫ = 0 :=
  Submodule.mem_orthogonal' _ _

/-- The rotation preserves the orthogonal complement of its axis. -/
theorem apply_mem_axisOf_orthogonal {b : V ≃ₗᵢ[ℝ] V} {x : V} (hx : x ∈ (axisOf b)ᗮ) : b x ∈ (axisOf b)ᗮ := by
  rw [mem_axisOf_orthogonal] at *
  intro y hy
  rw [← hy, LinearIsometryEquiv.inner_map_map]
  exact hx y hy

theorem symm_apply_mem_axisOf_orthogonal {b : V ≃ₗᵢ[ℝ] V} {x : V} (hx : x ∈ (axisOf b)ᗮ) : b.symm x ∈ (axisOf b)ᗮ := by
  rw [mem_axisOf_orthogonal] at *
  intro y hy
  rw [← b.inner_map_map, b.apply_symm_apply, hy]
  exact hx y hy

/-- The space spanned by the images of `v` under the powers of `b`. -/
def shifts (b : V ≃ₗᵢ[ℝ] V) (v : V) : Submodule ℝ V := Submodule.span ℝ (Set.range fun j : ℤ => (b ^ j) v)

theorem zpow_mem_shifts (b : V ≃ₗᵢ[ℝ] V) (v : V) (j : ℤ) : (b ^ j) v ∈ shifts b v := Submodule.subset_span ⟨j, rfl⟩

theorem self_mem_shifts (b : V ≃ₗᵢ[ℝ] V) (v : V) : v ∈ shifts b v := by simpa using zpow_mem_shifts b v 0

/-- The powers of `b` preserve this space. -/
theorem zpow_apply_mem_shifts {b : V ≃ₗᵢ[ℝ] V} {v x : V} (hx : x ∈ shifts b v) (j : ℤ) : (b ^ j) x ∈ shifts b v := by
  have h1 : (shifts b v).map ((b ^ j).toLinearEquiv : V →ₗ[ℝ] V) ≤ shifts b v := by
    rw [shifts, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have h2 := zpow_mem_shifts b v (j + i)
    rw [zpow_add] at h2
    exact h2
  exact h1 (Submodule.mem_map_of_mem hx)

theorem apply_mem_shifts {b : V ≃ₗᵢ[ℝ] V} {v x : V} (hx : x ∈ shifts b v) : b x ∈ shifts b v := by
  simpa using zpow_apply_mem_shifts hx 1

theorem symm_apply_mem_shifts {b : V ≃ₗᵢ[ℝ] V} {v x : V} (hx : x ∈ shifts b v) : b.symm x ∈ shifts b v := by
  have h1 := zpow_apply_mem_shifts hx (-1)
  rw [zpow_neg_one] at h1
  exact h1

theorem shifts_le {b : V ≃ₗᵢ[ℝ] V} {v : V} (hv : v ∈ (axisOf b)ᗮ) : shifts b v ≤ (axisOf b)ᗮ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  induction j with
  | zero => simpa using hv
  | succ i ih =>
    have h1 := apply_mem_axisOf_orthogonal ih
    change (b * b ^ (i : ℤ)) v ∈ _ at h1
    rwa [← zpow_one_add, add_comm] at h1
  | pred i ih =>
    have h1 := symm_apply_mem_axisOf_orthogonal ih
    change (b⁻¹ * b ^ (-(i : ℤ))) v ∈ _ at h1
    rwa [← zpow_neg_one, ← zpow_add, neg_add_eq_sub] at h1

variable [FiniteDimensional ℝ V]

/-- **The map `b - 1` is invertible on the orthogonal complement of the axis.** -/
theorem exists_sub_eq (b : V ≃ₗᵢ[ℝ] V) {y : V} (hy : y ∈ (axisOf b)ᗮ) : ∃ x ∈ (axisOf b)ᗮ, b x - x = y := by
  let f : V →ₗ[ℝ] V := (b.toLinearEquiv : V →ₗ[ℝ] V) - LinearMap.id
  have hf : ∀ x ∈ (axisOf b)ᗮ, f x ∈ (axisOf b)ᗮ := fun x hx => sub_mem (apply_mem_axisOf_orthogonal hx) hx
  have hinj : Function.Injective (f.restrict hf) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h1 : b x - x = 0 := congrArg Subtype.val hx
    exact (Submodule.disjoint_def.1 (axisOf b).orthogonal_disjoint) x (sub_eq_zero.1 h1) x.2
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨y, hy⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

theorem sum_pow_sub (b : V ≃ₗᵢ[ℝ] V) (w : V) (N : ℕ) :
    ∑ i ∈ Finset.range N, (b ^ i) (b w - w) = (b ^ N) w - w := by
  have h1 : ∀ i, (b ^ i) (b w - w) = (b ^ (i + 1)) w - (b ^ i) w := fun i => by
    rw [map_sub, pow_succ_apply]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  exact Finset.sum_range_sub (fun i => (b ^ i) w) N

/-- Every point returns under the powers of a rotation. -/
theorem exists_return (b : V ≃ₗᵢ[ℝ] V) (y : V) (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n ≥ N, ‖(b ^ n) y - y‖ < ε := by
  let u : ℕ → V := fun k => (b ^ (N * k)) y
  obtain ⟨a, _, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : V)) (r := ‖y‖))
    (x := u) fun k => by simp [u]
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε hε
  have h1 := hK (K + 1) (Nat.le_succ K)
  have h2 : φ K < φ (K + 1) := hφ (Nat.lt_succ_self K)
  refine ⟨N * (φ (K + 1) - φ K), Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  have h3 : u (φ (K + 1)) = (b ^ (N * φ K)) ((b ^ (N * (φ (K + 1) - φ K))) y) := by
    change (b ^ (N * φ (K + 1))) y = _
    rw [← pow_add_apply, ← mul_add, Nat.add_sub_cancel' h2.le]
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, h3] at h1
  change ‖(b ^ (N * φ K)) ((b ^ (N * (φ (K + 1) - φ K))) y) - (b ^ (N * φ K)) y‖ < ε at h1
  rwa [← map_sub, LinearIsometryEquiv.norm_map] at h1

variable {b : V ≃ₗᵢ[ℝ] V} {v : V}

/-- The images of `v` under the powers `b ^ (-i)` with `i ≥ 0` span the same space as all images. Their span is mapped into itself by
the inverse of `b`, and hence onto itself. -/
theorem shifts_le_span_neg : shifts b v ≤ Submodule.span ℝ (Set.range fun i : ℕ => (b ^ (-(i : ℤ))) v) := by
  set G := Submodule.span ℝ (Set.range fun i : ℕ => (b ^ (-(i : ℤ))) v) with hG
  have h1 : G.map (b.symm.toLinearEquiv : V →ₗ[ℝ] V) ≤ G := by
    conv_lhs => rw [hG]
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨i + 1, ?_⟩
    change (b ^ (-((i + 1 : ℕ) : ℤ))) v = (b⁻¹ * b ^ (-(i : ℤ))) v
    rw [← zpow_neg_one, ← zpow_add]
    congr 2
    push_cast
    ring
  have h2 : G.map (b.symm.toLinearEquiv : V →ₗ[ℝ] V) = G :=
    Submodule.eq_of_le_of_finrank_eq h1 (LinearEquiv.finrank_map_eq b.symm.toLinearEquiv G)
  have h3 : ∀ x ∈ G, b x ∈ G := fun x hx => by
    rw [← h2] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    change b (b.symm z) ∈ G
    rwa [b.apply_symm_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  induction j with
  | zero => exact Submodule.subset_span ⟨0, by simp⟩
  | succ i ih =>
    have h4 := h3 _ ih
    change (b * b ^ (i : ℤ)) v ∈ _ at h4
    rwa [← zpow_one_add, add_comm] at h4
  | pred i _ => exact Submodule.subset_span ⟨i + 1, by push_cast; rw [neg_add, sub_eq_add_neg]⟩

/-- Among the images of a nonzero vector orthogonal to the axis, one has a positive inner product with `v`. -/
theorem exists_inner_pos (hspan : shifts b v = (axisOf b)ᗮ) {y : V} (hy0 : y ≠ 0) (hy : y ∈ (axisOf b)ᗮ) :
    ∃ i : ℕ, 0 < ⟪(b ^ i) y, v⟫ := by
  by_contra h
  push Not at h
  obtain ⟨x, -, hx⟩ := exists_sub_eq b hy
  -- the sums start with zero and never increase
  let S : ℕ → ℝ := fun N => ⟪(b ^ N) x - x, v⟫
  have hS : ∀ N, S N = ∑ i ∈ Finset.range N, ⟪(b ^ i) y, v⟫ := fun N => by
    rw [← sum_inner, ← hx, sum_pow_sub]
  have hstep : ∀ N, S (N + 1) = S N + ⟪(b ^ N) y, v⟫ := fun N => by rw [hS, hS, Finset.sum_range_succ]
  have h0 : S 0 = 0 := by rw [hS, Finset.sum_range_zero]
  have hanti : Antitone S := antitone_nat_of_succ_le fun N => by linarith [hstep N, h N]
  -- but `b ^ N x` comes arbitrarily close to `x` for arbitrarily large `N`
  have hge : ∀ N, 0 ≤ S N := by
    intro N
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨n, hn, hn'⟩ := exists_return b x N (ε := -S N / (‖v‖ + 1)) (div_pos (by linarith) (by positivity))
    have h1 : -S n ≤ ‖(b ^ n) x - x‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : ‖(b ^ n) x - x‖ * (‖v‖ + 1) < -S N := (lt_div_iff₀ (by positivity)).1 hn'
    linarith [hanti hn, norm_nonneg ((b ^ n) x - x)]
  have hall : ∀ i : ℕ, ⟪(b ^ i) y, v⟫ = 0 := fun i => by
    linarith [hstep i, h i, hge (i + 1), hanti (Nat.zero_le i)]
  -- so `y` is orthogonal to all vectors `b ^ (-i) v`, and these span the orthogonal complement of the axis
  have h1 : y ∈ (Submodule.span ℝ (Set.range fun i : ℕ => (b ^ (-(i : ℤ))) v))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [← (b ^ i).inner_map_map]
      change ⟪(b ^ i) y, (b ^ i * b ^ (-(i : ℤ))) v⟫ = 0
      rw [zpow_neg, zpow_natCast, mul_inv_cancel]
      exact hall i
    | zero => exact inner_zero_right _
    | add z z' _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c z _ h1 => rw [inner_smul_right, h1, mul_zero]
  have h2 : y ∈ Submodule.span ℝ (Set.range fun i : ℕ => (b ^ (-(i : ℤ))) v) := shifts_le_span_neg (hspan ▸ hy)
  exact hy0 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal' _ _).1 h1 y h2))

/-- **Statement (13).** -/
theorem exists_good_directions (hspan : shifts b v = (axisOf b)ᗮ) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ κ > 0, ∀ y, ∃ i < L, κ * ‖b y - y‖ ≤ ⟪(b ^ i) y, v⟫ := by
  -- the unit sphere of the orthogonal complement of the axis
  let K : Set V := {y | ‖y‖ = 1 ∧ y ∈ (axisOf b)ᗮ}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq continuous_norm continuous_const).inter (Submodule.isClosed_orthogonal _)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact hy.1.le
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : ℕ × ℕ => {y : V | 1 / ((p.2 : ℝ) + 1) < ⟪(b ^ p.1) y, v⟫})
    (fun p => isOpen_lt continuous_const ((LinearIsometryEquiv.continuous (b ^ p.1)).inner continuous_const)) fun y hy => by
      have hy0 : y ≠ 0 := fun e => by
        have := hy.1
        rw [e, norm_zero] at this
        exact zero_ne_one this
      obtain ⟨i, hi⟩ := exists_inner_pos hspan hy0 hy.2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hi
      exact Set.mem_iUnion.2 ⟨(i, k), hk⟩
  set k₀ := t.sup Prod.snd with hk₀
  refine ⟨t.sup Prod.fst + 1, by omega, 1 / (2 * ((k₀ : ℝ) + 1)), by positivity, fun y => ?_⟩
  -- neither side changes if we replace `y` by its projection `p` to the orthogonal complement of the axis
  obtain ⟨e, he, p, hp, rfl⟩ := (axisOf b).exists_add_mem_mem_orthogonal y
  have he' : b e = e := he
  have hv : v ∈ (axisOf b)ᗮ := hspan ▸ self_mem_shifts b v
  have hinner : ∀ i : ℕ, ⟪(b ^ i) (e + p), v⟫ = ⟪(b ^ i) p, v⟫ := fun i => by
    have h1 : (b ^ i) e = e := by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ_apply, he', ih]
    rw [map_add, inner_add_left, h1, real_inner_comm, mem_axisOf_orthogonal.1 hv e he', zero_add]
  have hnorm : ‖b (e + p) - (e + p)‖ ≤ 2 * ‖p‖ := by
    have h1 : b (e + p) - (e + p) = b p - p := by
      rw [map_add, he']
      abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  by_cases hp0 : p = 0
  · refine ⟨0, by omega, ?_⟩
    have h1 : ‖b (e + p) - (e + p)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      rwa [hp0, norm_zero, mul_zero, ← hp0] at hnorm
    rw [h1, mul_zero, hinner, hp0, map_zero, inner_zero_left]
  · have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    obtain ⟨⟨i, k⟩, hik, h1⟩ := Set.mem_iUnion₂.1 (ht (show ‖p‖⁻¹ • p ∈ K from
      ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpn.ne'], Submodule.smul_mem _ _ hp⟩))
    change 1 / ((k : ℝ) + 1) < ⟪(b ^ i) (‖p‖⁻¹ • p), v⟫ at h1
    refine ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hik), ?_⟩
    have h2 : (k : ℝ) ≤ k₀ := by exact_mod_cast Finset.le_sup (f := Prod.snd) hik
    have h3 : 1 / ((k₀ : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [map_smul, inner_smul_left, conj_trivial] at h1
    have h4 : 1 / ((k₀ : ℝ) + 1) * ‖p‖ ≤ ⟪(b ^ i) p, v⟫ := by
      have h5 := mul_le_mul_of_nonneg_right (h3.trans h1.le) hpn.le
      rwa [mul_right_comm, inv_mul_cancel₀ hpn.ne', one_mul] at h5
    rw [hinner]
    calc 1 / (2 * ((k₀ : ℝ) + 1)) * ‖b (e + p) - (e + p)‖ ≤ 1 / (2 * ((k₀ : ℝ) + 1)) * (2 * ‖p‖) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 1 / ((k₀ : ℝ) + 1) * ‖p‖ := by field_simp
      _ ≤ _ := h4

end Paper4
