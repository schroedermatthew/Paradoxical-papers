import Paper4.RowTypes

/-!
# Paper 4: the displacement in the row of type B (Section 9.9)

Suppose that the images of the displacement `w` under the powers of `R` span a space of dimension at most `n - 2`. Its orthogonal
complement `F` is invariant under `R`. Near `F` and near the sphere only the two central motions of row B are available, so this row
uses all of these points in the sense of Lemma 2. But some of them are needed in row C.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι J : Type*} {r : ℝ} {row : ι → J} {s : ι → E ≃ᵢ E} {W : ι → Set E}

section Invariant

variable (R : E ≃ₗᵢ[ℝ] E) (w : E)

/-- The space spanned by the images of `w` under the powers of `R`. -/
def orbitSpan : Submodule ℝ E := Submodule.span ℝ (range fun i : ℤ => (R ^ i) w)

variable {R w}

theorem mem_orbitSpan_orthogonal {f : E} : f ∈ (orbitSpan R w)ᗮ ↔ ∀ i : ℤ, ⟪(R ^ i) w, f⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact h i
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a u _ hu => rw [real_inner_smul_left, hu, mul_zero]

theorem zpow_succ_apply (i : ℤ) (x : E) : (R ^ (1 + i)) x = R ((R ^ i) x) := by
  rw [zpow_one_add]
  rfl

theorem apply_mem_orthogonal {f : E} : R f ∈ (orbitSpan R w)ᗮ ↔ f ∈ (orbitSpan R w)ᗮ := by
  rw [mem_orbitSpan_orthogonal, mem_orbitSpan_orthogonal]
  constructor
  · intro h i
    have h1 := h (1 + i)
    rwa [zpow_succ_apply, LinearIsometryEquiv.inner_map_map] at h1
  · intro h i
    have h1 := h (-1 + i)
    have h2 := zpow_succ_apply (R := R) (-1 + i) w
    rw [show (1 : ℤ) + (-1 + i) = i by ring] at h2
    rw [h2, LinearIsometryEquiv.inner_map_map]
    exact h1

/-- The distance to the orthogonal complement is invariant. -/
theorem infDist_apply (y : E) : infDist (R y) ((orbitSpan R w)ᗮ : Set E) = infDist y ((orbitSpan R w)ᗮ : Set E) := by
  have h1 : R '' ((orbitSpan R w)ᗮ : Set E) = ((orbitSpan R w)ᗮ : Set E) := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact apply_mem_orthogonal.2 hg
    · intro hf
      refine ⟨R.symm f, ?_, R.apply_symm_apply f⟩
      have h2 : R (R.symm f) ∈ (orbitSpan R w)ᗮ := by rwa [R.apply_symm_apply]
      exact apply_mem_orthogonal.1 h2
  conv_lhs => rw [← h1]
  exact infDist_image R.isometry

theorem inner_le_infDist (y : E) : ⟪y, w⟫ ≤ infDist y ((orbitSpan R w)ᗮ : Set E) * ‖w‖ := by
  by_cases hw : w = 0
  · rw [hw, inner_zero_right, norm_zero, mul_zero]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [← div_le_iff₀ hw']
  refine (le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun f hf => ?_
  rw [div_le_iff₀ hw', dist_eq_norm]
  have h1 : ⟪w, f⟫ = 0 := by
    have := mem_orbitSpan_orthogonal.1 hf 0
    simpa using this
  have h2 : ⟪y, w⟫ = ⟪y - f, w⟫ := by rw [inner_sub_left, real_inner_comm w f, h1, sub_zero]
  rw [h2]
  exact real_inner_le_norm _ _

end Invariant

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Isoclinic rotations.** If `R² - 2 c R + 1 = 0`, then all images of `w` under the powers of `R` lie in the span of `w` and `R w`. -/
theorem finrank_orbitSpan_of_isoclinic {R : E ≃ₗᵢ[ℝ] E} {w : E} {c : ℝ} (h : ∀ x, R (R x) - (2 * c) • R x + x = 0) :
    finrank ℝ (orbitSpan R w) ≤ 2 := by
  classical
  let P : Submodule ℝ E := Submodule.span ℝ (({w, R w} : Finset E) : Set E)
  have hw : w ∈ P := Submodule.subset_span (by simp)
  have hRw : R w ∈ P := Submodule.subset_span (by simp)
  have hR : ∀ x ∈ P, R x ∈ P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hRw
      · have h2 : R (R w) = (2 * c) • R w - w := by
          rw [← sub_eq_zero, ← h w]
          abel
        rw [h2]
        exact P.sub_mem (P.smul_mem _ hRw) hw
    | zero =>
      rw [map_zero]
      exact P.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact P.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact P.smul_mem a hx
  have hR' : ∀ x ∈ P, R⁻¹ x ∈ P := by
    intro x hx
    have h1 := h (R⁻¹ x)
    rw [show R (R⁻¹ x) = x from R.apply_symm_apply x] at h1
    have h2 : R⁻¹ x = (2 * c) • x - R x := by
      rw [← sub_eq_zero, ← h1]
      abel
    rw [h2]
    exact P.sub_mem (P.smul_mem _ hx) (hR x hx)
  have hpow : ∀ i : ℤ, (R ^ i) w ∈ P := by
    intro i
    induction i using Int.induction_on with
    | zero => exact hw
    | succ i ih =>
      rw [add_comm, zpow_succ_apply]
      exact hR _ ih
    | pred i ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
      exact hR' _ ih
  haveI : FiniteDimensional ℝ P := FiniteDimensional.span_finset ℝ _
  refine (Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 hpow))).trans ?_
  exact (finrank_span_finset_le_card _).trans Finset.card_le_two

/-- **The displacement in the row of type B.** Let `R` be the quotient of the two central motions in row B, and `w` the displacement of
the third motion after the first central motion is undone. Then the vectors `R ^ i w` span a space of dimension greater than `n - 2`,
where `n` is the dimension of the whole space. -/
theorem OpenRows.orbitSpan_ge (h : OpenRows r row s W) (hr : 0 < r) {jB jC : J} (hne : jB ≠ jC)
    {b₁ b₂ e c p q : ι} (hB : TypeB row s jB b₁ b₂ e) (hC : TypeC row s jC c p q) :
    finrank ℝ E < finrank ℝ (orbitSpan ((orthogonalPart (s b₁))⁻¹ * orthogonalPart (s b₂)) ((s b₁).symm (s e 0))) + 2 := by
  borelize E
  set R := (orthogonalPart (s b₁))⁻¹ * orthogonalPart (s b₂) with hR
  set w := (s b₁).symm (s e 0) with hw
  by_contra hcon
  push Not at hcon
  let F := (orbitSpan R w)ᗮ
  have hF : 2 ≤ finrank ℝ F := by
    have := (orbitSpan R w).finrank_add_finrank_orthogonal
    change 2 ≤ finrank ℝ (orbitSpan R w)ᗮ
    omega
  -- the displacements
  have hsymm : ∀ {i i' : ι}, s i 0 = 0 → s i' 0 ≠ 0 → (s i).symm (s i' 0) ≠ 0 := fun {i i'} h0 h1 h2 => h1 (by
    have h3 := congrArg (s i) h2
    rwa [(s i).apply_symm_apply, h0] at h3)
  have hw0 : w ≠ 0 := hsymm hB.central₁ hB.moved
  let v : Bool → E := fun t => (s c).symm (s (cond t p q) 0)
  have hv0 : ∀ t, v t ≠ 0 := by
    rintro (_ | _)
    exacts [hsymm hC.central hC.moved₂, hsymm hC.central hC.moved₁]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  -- a point of `F` on the sphere
  obtain ⟨y, hy, hyv⟩ := exists_halfspaces (E := F) (fun t => F.orthogonalProjectionOnto (v t)) (by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    exact hF) (by omega) hr.le
  have hyv' : ∀ t, ⟪(y : E), v t⟫ ≤ 0 := fun t => by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hyv t
  have hy' : ‖(y : E)‖ = r := hy
  -- a thin shell
  obtain ⟨r', hr', hrr, h1, h2⟩ : ∃ r', 0 ≤ r' ∧ r' < r ∧ r ^ 2 - r' ^ 2 ≤ ‖w‖ ^ 2 / 2 ∧ ∀ t, r ^ 2 - r' ^ 2 ≤ ‖v t‖ ^ 2 := by
    have h4 : Continuous fun x : ℝ => r ^ 2 - x ^ 2 := by fun_prop
    have h3 : ∀ a : ℝ, 0 < a → ∀ᶠ x : ℝ in 𝓝 r, r ^ 2 - x ^ 2 < a := fun a ha => by
      refine h4.continuousAt.eventually_lt continuousAt_const ?_
      rw [sub_self]
      exact ha
    obtain ⟨x, ⟨⟨h5, h6⟩, hx0⟩, hxr⟩ := ((((h3 _ (by positivity : 0 < ‖w‖ ^ 2 / 2)).and (eventually_all.2 fun t =>
      h3 _ (pow_pos (norm_pos_iff.2 (hv0 t)) 2))).and (lt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Iio r))).exists
    exact ⟨x, hx0.le, hxr, h5.le, fun t => (h6 t).le⟩
  -- the points near `F`, and those among them that both motions of row C miss
  let T : Set E := shell E r' r ∩ {x | infDist x (F : Set E) < ‖w‖ / 4}
  let X : Set E := T ∩ (missed (v true) r ∩ missed (v false) r)
  have hT : IsOpen T := (isOpen_shell _ _).inter (isOpen_lt (continuous_infDist_pt _) continuous_const)
  have hX : IsOpen X := hT.inter ((isOpen_missed _ _).inter (isOpen_missed _ _))
  have hTw : ∀ x ∈ T, r < ‖x - w‖ := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_sub_sq_real]
    have h5 : ⟪x, w⟫ ≤ ‖w‖ / 4 * ‖w‖ := (inner_le_infDist x).trans (mul_le_mul_of_nonneg_right (le_of_lt hx3) hw'.le)
    have h6 : r' ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx1 hr' two_ne_zero
    nlinarith
  have hRapply : ∀ x, (s b₁).symm (s b₂ x) = R x := fun x => by
    rw [apply_of_central hB.central₂, IsometryEquiv.symm_apply_eq, apply_of_central hB.central₁]
    exact ((orthogonalPart (s b₁)).apply_symm_apply _).symm
  have hc : ∀ x, (s b₂).symm (s b₁ x) = R.symm x := fun x => by
    rw [IsometryEquiv.symm_apply_eq, ← (s b₁).apply_symm_apply (s b₂ _), hRapply, R.apply_symm_apply]
  have hTinv : ∀ x, R.symm x ∈ T ↔ x ∈ T := by
    have h3 : ∀ x, R x ∈ T ↔ x ∈ T := fun x => by
      change ((r' < ‖R x‖ ∧ ‖R x‖ < r) ∧ infDist (R x) (F : Set E) < ‖w‖ / 4) ↔ _
      rw [R.norm_map, infDist_apply]
      exact Iff.rfl
    intro x
    rw [← h3, R.apply_symm_apply]
  have hXne : X.Nonempty := by
    let a := (r' + r) / 2 / r
    have ha : a * r = (r' + r) / 2 := div_mul_cancel₀ _ hr.ne'
    have ha0 : 0 < a := by positivity
    have hn : ‖a • (y : E)‖ = (r' + r) / 2 := by rw [norm_smul, Real.norm_of_nonneg ha0.le, hy', ha]
    have hmiss : ∀ t, r < ‖a • (y : E) - v t‖ := fun t => by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [norm_sub_sq_real, hn, real_inner_smul_left]
      have h5 : a * ⟪(y : E), v t⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le (hyv' t)
      have h6 := h2 t
      nlinarith
    refine ⟨a • (y : E), ⟨⟨?_, ?_⟩, ?_⟩, hmiss true, hmiss false⟩
    · rw [hn]
      linarith
    · rw [hn]
      linarith
    · have h7 : infDist (a • (y : E)) (F : Set E) = 0 := infDist_zero_of_mem (F.smul_mem a y.2)
      have h8 : 0 < ‖w‖ / 4 := div_pos hw' (by norm_num)
      exact h7.trans_lt h8
  have hTfin : volume T ≠ ⊤ := ne_top_of_le_ne_top (volume_shell_ne_top r' r) (measure_mono fun x (hx : x ∈ T) => hx.1)
  -- Lemma 2
  let D : Bool → Set E := fun t => cond t T X
  let g : Bool → E ≃ᵢ E := fun t => cond t ((s b₁).trans (s b₂).symm) (IsometryEquiv.refl E)
  let M : Bool × Bool → Set E := fun k => cond k.1 (W (cond k.2 b₁ b₂)) (cond k.2 (W c) ∅)
  have hcB : ∀ b, row (cond b b₁ b₂) = jB := by
    rintro (_ | _)
    exacts [hB.mem₂, hB.mem₁]
  have hdBC : ∀ b, Disjoint (W (cond b b₁ b₂)) (W c) := fun b => h.disjoint _ _ fun h4 => hne ((hcB b).symm.trans
    ((congrArg row h4).trans hC.mem))
  have h3 := volume_le_of_open_marks hT hTfin (c := g) (D := D) (M := M) (by
      rintro (_ | _) x
      · exact Iff.rfl
      · change (s b₂).symm (s b₁ x) ∈ T ↔ _
        rw [hc, hTinv]) (by
      rintro (_ | _)
      exacts [hX, hT]) (by
      rintro (_ | _)
      exacts [fun x hx => hx.1, fun x hx => hx]) (by
      rintro ⟨_ | _, _ | _⟩
      exacts [isOpen_empty, h.isOpen _, h.isOpen _, h.isOpen _]) (by
      rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hk
      · exact absurd rfl hk
      · exact empty_disjoint _
      · exact empty_disjoint _
      · exact empty_disjoint _
      · exact disjoint_empty _
      · exact absurd rfl hk
      · exact (hdBC false).symm
      · exact (hdBC true).symm
      · exact disjoint_empty _
      · exact hdBC false
      · exact absurd rfl hk
      · exact h.disjoint _ _ hB.ne.symm
      · exact disjoint_empty _
      · exact hdBC true
      · exact h.disjoint _ _ hB.ne
      · exact absurd rfl hk) (by
      rintro (_ | _)
      · refine (h.dense_typeC hC hX (fun x hx => hx.1.1.2) (fun x hx => hx.2.1) fun x hx => hx.2.2).trans (closure_mono ?_)
        exact subset_union_left
      · exact h.dense_typeB hB hT (fun x hx => hx.1.2) hTw)
  rw [Fintype.sum_bool] at h3
  have h4 : volume T + volume X ≤ volume T + 0 := by rwa [add_zero]
  have h5 : volume X ≤ 0 := (ENNReal.add_le_add_iff_left hTfin).1 h4
  exact (hX.measure_pos volume hXne).ne' (le_antisymm h5 (zero_le))

end Paper4
