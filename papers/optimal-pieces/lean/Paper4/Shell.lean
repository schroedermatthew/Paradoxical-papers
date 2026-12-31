import Paper4.OpenRows
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Paper 4: three open pieces in each row, and the shell argument (Sections 2.1 and 3.4)
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {r : ℝ}

/-! ### Two open pieces are not enough -/

/-- **The volume argument of Section 2.1.** Let `A`, `B` and `W` be pairwise disjoint open subsets of the open ball,
and let `W` be nonempty. Then an image of `A` together with an image of `B` is not dense in the ball. -/
theorem not_dense_two (hE : 0 < finrank ℝ E) {A B W : Set E} (hA : IsOpen A) (hW : IsOpen W)
    (hWne : W.Nonempty) (hAs : A ⊆ ball 0 r) (hBs : B ⊆ ball 0 r) (hWs : W ⊆ ball 0 r) (hAB : Disjoint A B)
    (hAW : Disjoint A W) (hBW : Disjoint B W) (g h : E ≃ᵢ E) :
    ¬ball (0 : E) r ⊆ closure (g '' A ∪ h '' B) := by
  intro hsub
  haveI : Nontrivial E := finrank_pos_iff.1 hE
  have hcl : ∀ (k : E ≃ᵢ E) (S : Set E), closure (k '' S) = k '' closure S := fun k S =>
    (k.toHomeomorph.image_closure S).symm
  let B' := interior (closure B)
  have h1 : ball (0 : E) r ⊆ g '' closure A ∪ h '' B' := by
    intro x hx
    by_cases h2 : x ∈ closure (g '' A)
    · rw [hcl] at h2
      exact Or.inl h2
    · right
      have h3 : ball (0 : E) r \ closure (g '' A) ⊆ closure (h '' B) := by
        rintro z ⟨hz, hz'⟩
        have h4 := hsub hz
        rw [closure_union] at h4
        exact h4.resolve_left hz'
      have h4 : x ∈ interior (closure (h '' B)) :=
        interior_maximal h3 (isOpen_ball.sdiff isClosed_closure) ⟨hx, h2⟩
      rw [hcl] at h4
      have h5 : h '' B' = interior (h '' closure B) := h.toHomeomorph.image_interior _
      rw [h5]
      exact h4
  have h2 : volume (ball (0 : E) r) ≤ volume (closure A) + volume B' := by
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [volume_image_isometry, volume_image_isometry]
  have h3 : Disjoint (closure A) B' :=
    ((hAB.closure_right hA).mono_right interior_subset).closure_left isOpen_interior
  have h4 : Disjoint (closure A) W := hAW.closure_left hW
  have h5 : Disjoint B' W := (hBW.closure_left hW).mono_left interior_subset
  have h6 : volume (closure A) + volume B' + volume W ≤ volume (ball (0 : E) r) := by
    rw [← measure_union h3 isOpen_interior.measurableSet, ← measure_union (disjoint_union_left.2 ⟨h4, h5⟩)
      hW.measurableSet, ← Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E) r]
    refine measure_mono (union_subset (union_subset ?_ ?_) (hWs.trans ball_subset_closedBall))
    · exact closure_minimal (hAs.trans ball_subset_closedBall) isClosed_closedBall
    · exact interior_subset.trans (closure_minimal (hBs.trans ball_subset_closedBall) isClosed_closedBall)
  have h7 : volume (ball (0 : E) r) + volume W ≤ volume (ball (0 : E) r) := (add_le_add h2 le_rfl).trans h6
  exact absurd h7 (not_le.2 (ENNReal.lt_add_right measure_ball_lt_top.ne (hW.measure_pos _ hWne).ne'))

variable {ι J : Type*} {row : ι → J} {s : ι → E ≃ᵢ E} {W : ι → Set E}

/-- **Three open pieces in each row** (Section 2.1), if some other row has a nonempty open piece. -/
theorem OpenRows.three_le [Finite ι] (h : OpenRows r row s W) (hE : 0 < finrank ℝ E) {j : J} {i' : ι}
    (hi' : row i' ≠ j) (hne : (W i').Nonempty) : 3 ≤ {i | row i = j ∧ (W i).Nonempty}.ncard := by
  by_contra! hlt
  set K := {i | row i = j ∧ (W i).Nonempty} with hK
  have h1 : ball (0 : E) r ⊆ closure (⋃ i ∈ K, s i '' W i) := by
    refine (h.dense j).trans (closure_mono (iUnion₂_subset fun i hi x hx => ?_))
    exact mem_iUnion₂.2 ⟨i, ⟨hi, (hx.imp fun _ h => h.1)⟩, hx⟩
  have hd : ∀ i ∈ K, Disjoint (W i) (W i') := fun i hi => h.disjoint i i' fun e => hi' (e ▸ hi.1)
  have h2 : K.ncard = 0 ∨ K.ncard = 1 ∨ K.ncard = 2 := by omega
  rcases h2 with h2 | h2 | h2
  · rw [ncard_eq_zero (toFinite _)] at h2
    refine not_dense_two (A := ∅) (B := ∅) hE isOpen_empty (h.isOpen i') hne (empty_subset _) (empty_subset _)
      (h.subset i') (disjoint_empty _) (empty_disjoint _) (empty_disjoint _) (IsometryEquiv.refl E)
      (IsometryEquiv.refl E) ?_
    rw [h2] at h1
    simpa using h1
  · obtain ⟨a, ha⟩ := ncard_eq_one.1 h2
    refine not_dense_two (A := W a) (B := ∅) hE (h.isOpen a) (h.isOpen i') hne (h.subset a) (empty_subset _)
      (h.subset i') (disjoint_empty _) (hd a (by rw [ha]; rfl)) (empty_disjoint _) (s a)
      (IsometryEquiv.refl E) ?_
    rw [ha] at h1
    simpa using h1
  · obtain ⟨a, b, hab, he⟩ := ncard_eq_two.1 h2
    refine not_dense_two (A := W a) (B := W b) hE (h.isOpen a) (h.isOpen i') hne (h.subset a) (h.subset b)
      (h.subset i') (h.disjoint a b hab) (hd a (by rw [he]; exact Or.inl rfl)) (hd b (by rw [he]; exact Or.inr rfl))
      (s a) (s b) ?_
    rw [he, biUnion_pair] at h1
    exact h1

/-! ### More than half of a thin shell -/

/-- The shell between the spheres of radius `r'` and `r`. -/
def shell (E : Type*) [NormedAddCommGroup E] (r' r : ℝ) : Set E := {x | r' < ‖x‖ ∧ ‖x‖ < r}

theorem isOpen_shell (r' r : ℝ) : IsOpen (shell E r' r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem shell_subset_ball (r' r : ℝ) : shell E r' r ⊆ ball 0 r := fun _ hx => mem_ball_zero_iff.2 hx.2

theorem volume_shell_ne_top (r' r : ℝ) : volume (shell E r' r) ≠ ⊤ :=
  ((measure_mono (shell_subset_ball r' r)).trans_lt measure_ball_lt_top).ne

/-- The points that a ball about `v` of radius `r` misses. -/
def missed (v : E) (r : ℝ) : Set E := {y | r < ‖y - v‖}

theorem isOpen_missed (v : E) (r : ℝ) : IsOpen (missed v r) :=
  isOpen_lt continuous_const (by fun_prop)

/-- **A displaced ball misses more than half of a thin shell** (Section 3.4). -/
theorem volume_shell_lt (hE : 2 ≤ finrank ℝ E) {r' : ℝ} (hr' : 0 ≤ r') (hrr : r' < r) {v : E} (hv : v ≠ 0)
    (hthin : r ^ 2 - r' ^ 2 ≤ ‖v‖ ^ 2) :
    volume (shell E r' r) < 2 * volume (missed v r ∩ shell E r' r) := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- the points of the shell with a nonpositive product are missed
  have h1 : ∀ y ∈ shell E r' r, ⟪y, v⟫ ≤ 0 → y ∈ missed v r := by
    intro y hy h
    change r < ‖y - v‖
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_sub_sq_real]
    have h2 : r' ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ hy.1 hr' two_ne_zero
    linarith
  set S := shell E r' r with hS
  set G := missed v r ∩ S ∩ {y | 0 < ⟪y, v⟫} with hG
  set T := S \ missed v r with hT
  have hGo : IsOpen G := ((isOpen_missed v r).inter (isOpen_shell r' r)).inter
    (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  -- there are missed points on the other side of the hyperplane too
  have hGne : G.Nonempty := by
    obtain ⟨u, hu, hu'⟩ := exists_halfspaces (κ := Bool) (fun b => cond b v (-v))
      (by rw [Nat.card_eq_fintype_card, Fintype.card_bool]; exact hE) (by omega)
      (r := (r' + r) / 2) (by linarith)
    have h2 : ⟪u, v⟫ = 0 := by
      have h3 := hu' true
      have h4 := hu' false
      change ⟪u, v⟫ ≤ 0 at h3
      change ⟪u, -v⟫ ≤ 0 at h4
      rw [inner_neg_right] at h4
      linarith
    have h3 : u ∈ S := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
    have h4 : ∀ᶠ ε : ℝ in 𝓝 0, u + ε • v ∈ missed v r ∩ S := by
      have h5 : Continuous fun ε : ℝ => u + ε • v := by fun_prop
      refine h5.continuousAt.eventually_mem ?_
      rw [zero_smul, add_zero]
      exact ((isOpen_missed v r).inter (isOpen_shell r' r)).mem_nhds ⟨h1 u h3 h2.le, h3⟩
    obtain ⟨ε, hε, hε0⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨_, hε, ?_⟩
    change 0 < ⟪u + ε • v, v⟫
    rw [inner_add_left, h2, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos hε0 (by positivity)
  -- the reflection moves the points that are not missed to missed points
  have h2 : volume T + volume G ≤ volume (missed v r ∩ S) := by
    have h3 : volume T = volume (-T) := (Measure.measure_neg volume T).symm
    have h4 : ∀ y ∈ -T, y ∈ S ∧ ⟪y, v⟫ < 0 := by
      intro y hy
      have hy' : -y ∈ T := hy
      refine ⟨⟨by rw [← norm_neg]; exact hy'.1.1, by rw [← norm_neg]; exact hy'.1.2⟩, ?_⟩
      by_contra! h5
      refine hy'.2 (h1 _ hy'.1 ?_)
      rw [inner_neg_left]
      linarith
    have h5 : Disjoint (-T) G := disjoint_left.2 fun y hy hy' => (h4 y hy).2.not_gt hy'.2
    rw [h3, ← measure_union h5 hGo.measurableSet]
    refine measure_mono (union_subset (fun y hy => ⟨h1 y (h4 y hy).1 (h4 y hy).2.le, (h4 y hy).1⟩) fun y hy => hy.1)
  have h3 : volume S = volume (missed v r ∩ S) + volume T := by
    rw [inter_comm, hT]
    exact (measure_inter_add_diff S (isOpen_missed v r).measurableSet).symm
  have hfin : volume T ≠ ⊤ := ((measure_mono diff_subset).trans_lt (volume_shell_ne_top r' r).lt_top).ne
  rw [h3, two_mul]
  refine ENNReal.add_lt_add_left ((measure_mono inter_subset_right).trans_lt (volume_shell_ne_top r' r).lt_top).ne ?_
  exact (ENNReal.lt_add_right hfin (hGo.measure_pos _ hGne).ne').trans_le h2

end Paper4
