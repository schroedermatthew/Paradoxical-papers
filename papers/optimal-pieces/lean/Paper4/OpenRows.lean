import Paper4.Lemma2

/-!
# Paper 4: open rows and the motions that reach a boundary point (Section 2)

A solution of (1) for the ball gives disjoint open subsets `W i` of the open ball such that in every row the images
are dense in the ball. The lower bounds use little more than these open sets.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace

/-- The isometries of a space act on it. -/
instance isometryAction {E : Type*} [PseudoEMetricSpace E] : MulAction (E ≃ᵢ E) E where
  smul s x := s x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem isometry_smul {E : Type*} [PseudoEMetricSpace E] (s : E ≃ᵢ E) (x : E) : s • x = s x := rfl

theorem isometry_inv_smul {E : Type*} [PseudoEMetricSpace E] (s : E ≃ᵢ E) (x : E) : s⁻¹ • x = s.symm x := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### At most `n` closed half-spaces have a common point on the sphere -/

/-- For at most `n` vectors in a space of dimension `n` there is a point `y` of norm `r` whose inner products with
all these vectors are nonpositive. -/
theorem exists_halfspaces [FiniteDimensional ℝ E] {κ : Type*} [Finite κ] (w : κ → E)
    (hκ : Nat.card κ ≤ finrank ℝ E) (hE : 0 < finrank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ y : E, ‖y‖ = r ∧ ∀ k, ⟪y, w k⟫ ≤ 0 := by
  classical
  haveI := Fintype.ofFinite κ
  haveI : Nontrivial E := finrank_pos_iff.1 hE
  rcases isEmpty_or_nonempty κ with h0 | ⟨⟨k₀⟩⟩
  · obtain ⟨y, hy⟩ := exists_norm_eq E hr
    exact ⟨y, hy, fun k => h0.elim k⟩
  · -- a vector orthogonal to all but one of the given vectors
    let K : Submodule ℝ E := Submodule.span ℝ (range fun k : {k // k ≠ k₀} => w k)
    have h1 : finrank ℝ K < finrank ℝ E := by
      refine (finrank_range_le_card fun k : {k // k ≠ k₀} => w k).trans_lt (lt_of_lt_of_le ?_ hκ)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := k₀) (by simp)
    have h2 : Kᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff]
      intro h
      rw [h, finrank_top] at h1
      exact lt_irrefl _ h1
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    have h3 : ∀ k, k ≠ k₀ → ⟪y, w k⟫ = 0 := fun k hk => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal K y).1 hyK _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    -- choose its sign and its length
    obtain ⟨z, hz0, hz⟩ : ∃ z : E, z ≠ 0 ∧ ∀ k, ⟪z, w k⟫ ≤ 0 := by
      rcases le_total ⟪y, w k₀⟫ 0 with h | h
      · refine ⟨y, hy0, fun k => ?_⟩
        by_cases hk : k = k₀
        · rwa [hk]
        · exact (h3 k hk).le
      · refine ⟨-y, neg_ne_zero.2 hy0, fun k => ?_⟩
        rw [inner_neg_left]
        by_cases hk : k = k₀
        · rw [hk]
          linarith
        · rw [h3 k hk, neg_zero]
    refine ⟨(r / ‖z‖) • z, ?_, fun k => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
    · rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hz k)

/-! ### Open rows -/

variable {ι J : Type*}

/-- **Open rows in the ball** of radius `r` about zero. The open sets `W i` are pairwise disjoint subsets of the
open ball. Their images under the isometries `s i` lie in the open ball too, and in each row the images together are
dense in it. -/
structure OpenRows (r : ℝ) (row : ι → J) (s : ι → E ≃ᵢ E) (W : ι → Set E) : Prop where
  isOpen : ∀ i, IsOpen (W i)
  subset : ∀ i, W i ⊆ ball 0 r
  disjoint : ∀ i i', i ≠ i' → Disjoint (W i) (W i')
  image : ∀ i, s i '' W i ⊆ ball 0 r
  dense : ∀ j, ball (0 : E) r ⊆ closure (⋃ i ∈ {i | row i = j}, s i '' W i)

variable {r : ℝ} {row : ι → J} {s : ι → E ≃ᵢ E} {W : ι → Set E}

theorem OpenRows.isOpen_image (h : OpenRows r row s W) (i : ι) : IsOpen (s i '' W i) :=
  (s i).toHomeomorph.isOpenMap _ (h.isOpen i)

/-- **Motions that miss a boundary point.** If `y` has norm `r`, and all translations `v ≠ 0` in the row satisfy
`⟪y, v⟫ ≤ 0`, then only the central motions of the row reach the points near `y`. -/
theorem OpenRows.near_boundary [Finite ι] (h : OpenRows r row s W) {j : J} {y : E} (hy : ‖y‖ = r)
    (hv : ∀ i, row i = j → s i 0 ≠ 0 → ⟪y, s i 0⟫ ≤ 0) :
    ∃ N, IsOpen N ∧ y ∈ N ∧ N ∩ ball 0 r ⊆ closure (⋃ i ∈ {i | row i = j ∧ s i 0 = 0}, s i '' W i) := by
  refine ⟨⋂ i ∈ {i | row i = j ∧ s i 0 ≠ 0}, (closedBall (s i 0) r)ᶜ,
    (toFinite _).isOpen_biInter fun i _ => isClosed_closedBall.isOpen_compl, ?_, ?_⟩
  · refine mem_iInter₂.2 fun i hi => ?_
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
    have h1 := hv i hi.1 hi.2
    have h2 : 0 < ‖s i 0‖ := norm_pos_iff.2 hi.2
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_sub_sq_real, hy]
    nlinarith
  · refine subset_closure_of_disjoint
      (A := ⋃ i ∈ {i | row i = j ∧ s i 0 ≠ 0}, s i '' W i) (((toFinite _).isOpen_biInter fun i _ =>
        isClosed_closedBall.isOpen_compl).inter isOpen_ball) (fun x hx => ?_) ?_
    · refine closure_mono ?_ (h.dense j hx.2)
      refine iUnion₂_subset fun i hi z hz => ?_
      by_cases h0 : s i 0 = 0
      · exact Or.inr (mem_iUnion₂.2 ⟨i, ⟨hi, h0⟩, hz⟩)
      · exact Or.inl (mem_iUnion₂.2 ⟨i, ⟨hi, h0⟩, hz⟩)
    · rw [disjoint_left]
      rintro x ⟨hx, _⟩ hx'
      obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 hx'
      refine mem_iInter₂.1 hx i hi (ball_subset_closedBall ?_)
      rw [← (s i).image_ball]
      exact ⟨z, h.subset i hz, rfl⟩

/-- A boundary point lies in the closure of every open set that contains it, cut with the ball. -/
theorem nonempty_inter_ball (hr : 0 < r) {y : E} (hy : ‖y‖ = r) {N : Set E} (hN : IsOpen N) (hyN : y ∈ N) :
    (N ∩ ball 0 r).Nonempty := by
  have h1 : y ∈ closure (ball (0 : E) r) := by
    rw [closure_ball _ hr.ne', mem_closedBall_zero_iff, hy]
  exact mem_closure_iff.1 h1 N hN hyN

/-- **A row with at most `n` pieces has a central motion.** -/
theorem OpenRows.exists_central [FiniteDimensional ℝ E] [Finite ι] (h : OpenRows r row s W) (hr : 0 < r)
    (hE : 0 < finrank ℝ E) {j : J} (hcard : Nat.card {i // row i = j} ≤ finrank ℝ E) :
    ∃ i, row i = j ∧ s i 0 = 0 := by
  by_contra! h0
  obtain ⟨y, hy, hv⟩ := exists_halfspaces (fun i : {i // row i = j} => s i 0) hcard hE hr.le
  obtain ⟨N, hN, hyN, hsub⟩ := h.near_boundary (j := j) hy fun i hi _ => hv ⟨i, hi⟩
  obtain ⟨z, hz⟩ := nonempty_inter_ball hr hy hN hyN
  have h1 : ⋃ i ∈ {i | row i = j ∧ s i 0 = 0}, s i '' W i = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.1 hx
    exact h0 i hi.1 hi.2
  rw [h1, closure_empty] at hsub
  exact hsub hz

/-- **Two rows that cannot occur together.** Let the row `j'` have just one central motion and `γ` other ones, and
let another row `j` have `k` central motions and `β` other ones. Then `β + k γ` is greater than the dimension. -/
theorem OpenRows.not_two_rows [FiniteDimensional ℝ E] [Finite ι] (h : OpenRows r row s W) (hr : 0 < r)
    (hE : 0 < finrank ℝ E) {j j' : J} (hjj : j ≠ j') {c : ι} (hc : row c = j') (hc0 : s c 0 = 0)
    (huniq : ∀ i, row i = j' → s i 0 = 0 → i = c) :
    finrank ℝ E < Nat.card {i // row i = j ∧ s i 0 ≠ 0} +
      Nat.card {i // row i = j ∧ s i 0 = 0} * Nat.card {i // row i = j' ∧ s i 0 ≠ 0} := by
  by_contra! hcard
  -- choose a boundary point `y`
  obtain ⟨y, hy, hv⟩ := exists_halfspaces (κ := {i // row i = j ∧ s i 0 ≠ 0} ⊕
      ({i // row i = j ∧ s i 0 = 0} × {i // row i = j' ∧ s i 0 ≠ 0}))
    (Sum.elim (fun i => s i 0) fun p => orthogonalPart (s p.1) ((orthogonalPart (s c)).symm (s p.2 0)))
    (by rwa [Nat.card_sum, Nat.card_prod]) hE hr.le
  -- only the central motions of the row `j` reach the points near `y`
  obtain ⟨N, hN, hyN, hsub⟩ := h.near_boundary (j := j) hy fun i hi hi0 => hv (Sum.inl ⟨i, hi, hi0⟩)
  -- the points near the origins of `y` belong to the central piece of the row `j'`, up to closure
  have h1 : ∀ b : {i // row i = j ∧ s i 0 = 0}, ∃ N', IsOpen N' ∧ s c ((s b).symm y) ∈ N' ∧
      N' ∩ ball 0 r ⊆ closure (s c '' W c) := by
    intro b
    have h2 : (s b).symm y = (orthogonalPart (s b)).symm y := by
      apply (s b).injective
      rw [(s b).apply_symm_apply, apply_of_central b.2.2, LinearIsometryEquiv.apply_symm_apply]
    obtain ⟨N', hN', hyN', hsub'⟩ := h.near_boundary (j := j') (y := s c ((s b).symm y))
      (by rw [norm_of_central hc0, norm_of_central (symm_central b.2.2), hy]) fun i hi hi0 => by
        have h3 := hv (Sum.inr (b, ⟨i, hi, hi0⟩))
        rw [apply_of_central hc0, h2, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.inner_map_eq_flip,
          LinearIsometryEquiv.symm_symm]
        exact h3
    refine ⟨N', hN', hyN', hsub'.trans (closure_mono (iUnion₂_subset fun i hi => ?_))⟩
    rw [huniq i hi.1 hi.2]
  choose N' hN' hyN' hsub' using h1
  let O : Set E := N ∩ ⋂ b : {i // row i = j ∧ s i 0 = 0}, (fun z => s c ((s b).symm z)) ⁻¹' N' b
  have hO : IsOpen O := hN.inter (isOpen_iInter_of_finite fun b =>
    (hN' b).preimage ((s c).continuous.comp (s b).symm.continuous))
  obtain ⟨z, hzO, hzB⟩ := nonempty_inter_ball hr hy hO ⟨hyN, mem_iInter.2 hyN'⟩
  -- there is a point near `y` whose origin belongs to two pieces, up to closure
  obtain ⟨x, ⟨hxO, hxB⟩, hx⟩ := mem_closure_iff.1 (hsub ⟨hzO.1, hzB⟩) (O ∩ ball 0 r) (hO.inter isOpen_ball)
    ⟨hzO, hzB⟩
  obtain ⟨b, hb, w, hw, rfl⟩ := mem_iUnion₂.1 hx
  have h2 := mem_iInter.1 hxO.2 ⟨b, hb⟩
  rw [mem_preimage, (s b).symm_apply_apply] at h2
  have h3 : s c w ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff, norm_of_central hc0]
    exact mem_ball_zero_iff.1 (h.subset b hw)
  have h4 : s c w ∈ closure (s c '' W c) := hsub' ⟨b, hb⟩ ⟨h2, h3⟩
  have h5 : w ∈ closure (W c) := by
    have h6 : (s c).toHomeomorph '' closure (W c) = closure (s c '' W c) := (s c).toHomeomorph.image_closure _
    rw [← h6] at h4
    obtain ⟨w', hw', h7⟩ := h4
    rwa [← (s c).injective h7]
  have h6 : b ≠ c := by
    rintro rfl
    exact hjj (hb.1.symm.trans hc)
  exact ((h.disjoint b c h6).closure_right (h.isOpen b)).le_bot ⟨hw, h5⟩

end Paper4
