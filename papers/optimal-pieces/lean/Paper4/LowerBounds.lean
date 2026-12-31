import Paper4.RowCount
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Paper 4: the lower bounds in Theorem 1 (Sections 2 and 3)

Real balls and rational balls are treated in the same way. In both cases the pieces of a solution have open
representatives, and these form open rows. For the rational ball it is enough that the pieces are relatively open.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module
open scoped Pointwise

/-! ### Open representatives of the pieces -/

section Representatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι J : Type*} {r : ℝ} {row : ι → J}
  {s : ι → E ≃ᵢ E} {P : ι → Set E} {B : Set E}

theorem subset_ball_of_isOpen (hr : 0 < r) {O : Set E} (hO : IsOpen O) (h : O ⊆ closedBall 0 r) :
    O ⊆ ball 0 r := by
  rw [← interior_closedBall (0 : E) hr.ne']
  exact interior_maximal h hO

theorem isMeagre_sphere [FiniteDimensional ℝ E] (c : E) (hr : 0 < r) : IsMeagre (sphere c r) := by
  refine IsNowhereDense.isMeagre ?_
  rw [isClosed_sphere.isNowhereDense_iff]
  exact interior_sphere c hr.ne'

/-- **Real balls.** The open representatives of pieces with the property of Baire form open rows. -/
theorem exists_openRows_of_baire [FiniteDimensional ℝ E] [Finite ι] (hr : 0 < r) (hB : ball 0 r ⊆ B)
    (hB' : B ⊆ closedBall 0 r) (h : IsSolution B row s P) (hP : ∀ i, BaireMeasurableSet (P i)) :
    ∃ W : ι → Set E, OpenRows r row s W := by
  choose O hO hPO using fun i => (hP i).residualEq_isOpen
  -- the points where a piece and its representative differ
  let e : ι → Set E := fun i => {x | ¬(x ∈ P i ↔ x ∈ O i)}
  have he : ∀ i, IsMeagre (e i) := fun i => by
    change (e i)ᶜ ∈ residual E
    filter_upwards [hPO i] with x hx
    exact not_not.2 hx
  have hopen : ∀ i, IsOpen (O i ∩ ball 0 r) := fun i => (hO i).inter isOpen_ball
  have himage : ∀ i, IsOpen (s i '' (O i ∩ ball 0 r)) := fun i => (s i).toHomeomorph.isOpenMap _ (hopen i)
  refine ⟨fun i => O i ∩ ball 0 r, hopen, fun i => inter_subset_right, fun i i' hii => ?_, fun i => ?_, fun j => ?_⟩
  · by_contra h1
    rw [disjoint_iff_inter_eq_empty, ← Ne, ← nonempty_iff_ne_empty] at h1
    refine not_isMeagre_of_isOpen ((hopen i).inter (hopen i')) h1 (((he i).union (he i')).mono ?_)
    rintro x ⟨⟨hx, _⟩, hx', _⟩
    by_contra h2
    simp only [e, mem_union, mem_setOf_eq, not_or, not_not] at h2
    exact hii (h.disjoint x i i' (h2.1.2 hx) (h2.2.2 hx'))
  · refine subset_ball_of_isOpen hr (himage i) ?_
    rintro _ ⟨x, hx, rfl⟩
    by_contra h1
    have h2 : IsOpen (O i ∩ ball 0 r ∩ s i ⁻¹' (closedBall 0 r)ᶜ) :=
      (hopen i).inter (isClosed_closedBall.isOpen_compl.preimage (s i).continuous)
    refine not_isMeagre_of_isOpen h2 ⟨x, hx, h1⟩ ((he i).mono ?_)
    rintro y ⟨⟨hy, _⟩, hy'⟩ h3
    exact hy' (hB' (h.maps i y (h3.2 hy)))
  · intro y hy
    refine mem_closure_iff.2 fun N hN hyN => ?_
    by_contra h1
    have h2 : IsMeagre (⋃ i, s i '' (e i ∪ sphere 0 r)) :=
      isMeagre_iUnion fun i => (s i).toHomeomorph.isInducing.isMeagre_image ((he i).union (isMeagre_sphere 0 hr))
    refine not_isMeagre_of_isOpen (hN.inter isOpen_ball) ⟨y, hyN, hy⟩ (h2.mono ?_)
    rintro z ⟨hzN, hzB⟩
    obtain ⟨i, ⟨hi, hz⟩, _⟩ := h.target j z (hB hzB)
    refine mem_iUnion.2 ⟨i, (s i).symm z, ?_, (s i).apply_symm_apply z⟩
    change (s i).symm z ∈ P i at hz
    by_contra h3
    rw [mem_union, not_or] at h3
    have h4 : (s i).symm z ∈ O i := (not_not.1 h3.1).1 hz
    have h5 : (s i).symm z ∈ ball (0 : E) r := by
      rw [← closedBall_diff_sphere]
      exact ⟨hB' (h.subset i hz), h3.2⟩
    exact h1 ⟨z, hzN, mem_iUnion₂.2 ⟨i, hi, _, ⟨h4, h5⟩, (s i).apply_symm_apply z⟩⟩

/-- **Dense subsets of the ball**, for instance its rational points. Relatively open pieces have representatives
that form open rows. -/
theorem exists_openRows_of_dense (hr : 0 < r) (hB : B ⊆ ball 0 r) (hB' : ball 0 r ⊆ closure B)
    (h : IsSolution B row s P) (hP : ∀ i, ∃ O, IsOpen O ∧ O ∩ B = P i) :
    ∃ W : ι → Set E, OpenRows r row s W := by
  choose O hO hOP using hP
  have hopen : ∀ i, IsOpen (O i ∩ ball 0 r) := fun i => (hO i).inter isOpen_ball
  refine ⟨fun i => O i ∩ ball 0 r, hopen, fun i => inter_subset_right, fun i i' hii => ?_, fun i => ?_, fun j => ?_⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨b, ⟨hb, hb'⟩, hbB⟩ := mem_closure_iff.1 (hB' hx.2) _ ((hopen i).inter (hopen i')) ⟨hx, hx'⟩
    refine hii (h.disjoint b i i' ?_ ?_)
    · rw [← hOP]
      exact ⟨hb.1, hbB⟩
    · rw [← hOP]
      exact ⟨hb'.1, hbB⟩
  · refine subset_ball_of_isOpen hr ((s i).toHomeomorph.isOpenMap _ (hopen i)) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : x ∈ closure (P i) := by
      refine mem_closure_iff.2 fun N hN hxN => ?_
      obtain ⟨b, ⟨hbN, hb⟩, hbB⟩ := mem_closure_iff.1 (hB' hx.2) _ (hN.inter (hopen i)) ⟨hxN, hx⟩
      refine ⟨b, hbN, ?_⟩
      rw [← hOP]
      exact ⟨hb.1, hbB⟩
    have h2 : closure (P i) ⊆ s i ⁻¹' closedBall 0 r :=
      closure_minimal (fun y hy => ball_subset_closedBall (hB (h.maps i y hy)))
        (isClosed_closedBall.preimage (s i).continuous)
    exact h2 h1
  · refine hB'.trans (closure_mono fun b hb => ?_)
    obtain ⟨i, ⟨hi, hbP⟩, _⟩ := h.target j b hb
    change (s i).symm b ∈ P i at hbP
    refine mem_iUnion₂.2 ⟨i, hi, (s i).symm b, ⟨?_, hB (h.subset i hbP)⟩, (s i).apply_symm_apply b⟩
    rw [← hOP] at hbP
    exact hbP.1

end Representatives

/-! ### The number of pieces in Theorem 1 -/

/-- **The number `p(n, m)`** in Theorem 1, formula (2). -/
def pieceNumber (n m : ℕ) : ℕ := if n = 3 then 3 * m else if n = 4 then max (3 * m) (4 * m - 3) else 4 * m - 2

/-- Only one row can have central motions only, because the center has only one origin. -/
theorem IsSolution.central_row_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι J : Type*} {row : ι → J}
    {s : ι → E ≃ᵢ E} {P : ι → Set E} {B : Set E} (hP : IsSolution B row s P) (h0 : (0 : E) ∈ B) (j j' : J)
    (hj : ∀ i, row i = j → s i 0 = 0) (hj' : ∀ i, row i = j' → s i 0 = 0) : j = j' := by
  obtain ⟨i, ⟨hi, h1⟩, _⟩ := hP.target j 0 h0
  obtain ⟨i', ⟨hi', h2⟩, _⟩ := hP.target j' 0 h0
  change (s i).symm 0 ∈ P i at h1
  change (s i').symm 0 ∈ P i' at h2
  rw [symm_central (hj i hi)] at h1
  rw [symm_central (hj' i' hi')] at h2
  rw [← hi, ← hi', hP.disjoint 0 i i' h1 h2]

/-- **The lower bound for open rows.** Only one row can have central motions only, because the center has only
one origin. -/
theorem OpenRows.pieceNumber_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {m : ℕ} {r : ℝ} {row : ι → Fin m} {s : ι → E ≃ᵢ E}
    {W P : ι → Set E} {B : Set E} (h : OpenRows r row s W) (hr : 0 < r) (hP : IsSolution B row s P)
    (h0 : (0 : E) ∈ B) (hn : 3 ≤ finrank ℝ E) (hm : 2 ≤ m) : pieceNumber (finrank ℝ E) m ≤ Nat.card ι := by
  borelize E
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨h1, h2, h3⟩ := h.count hr hn (hP.central_row_unique h0)
  rw [Fintype.card_fin] at h1 h2 h3
  unfold pieceNumber
  split_ifs with h4 h5
  · exact h1
  · have h6 := h2 (by omega)
    omega
  · have h6 := h3 (by omega)
    omega

/-- The values in Figure 1, for two to five copies. -/
theorem pieceNumber_table : (List.map (pieceNumber 3) [2, 3, 4, 5] = [6, 9, 12, 15]) ∧
    (List.map (pieceNumber 4) [2, 3, 4, 5] = [6, 9, 13, 17]) ∧
      ∀ n ≥ 5, List.map (pieceNumber n) [2, 3, 4, 5] = [6, 10, 14, 18] := by
  refine ⟨rfl, rfl, fun n hn => ?_⟩
  have h1 : n ≠ 3 := by omega
  have h2 : n ≠ 4 := by omega
  simp [pieceNumber, h1, h2]

/-! ### Moving a solution -/

section Move

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z]

/-- A motion `g` carries a solution for `B` to a solution for `g • B`. -/
theorem IsSolution.smul {B : Set Z} {row : ι → J} {s : ι → Γ} {P : ι → Set Z} (h : IsSolution B row s P) (g : Γ) :
    IsSolution (g • B) row (fun i => g * s i * g⁻¹) fun i => g • P i := by
  refine ⟨⟨fun i => smul_set_mono (h.subset i), fun x i i' hx hx' => ?_, fun i x hx => ?_, fun j y hy => ?_⟩,
    fun x hx => ?_⟩
  · rw [mem_smul_set_iff_inv_smul_mem] at hx hx'
    exact h.disjoint _ i i' hx hx'
  · rw [mem_smul_set_iff_inv_smul_mem] at hx ⊢
    have h1 := h.maps i _ hx
    rwa [mul_smul, mul_smul, inv_smul_smul]
  · rw [mem_smul_set_iff_inv_smul_mem] at hy
    refine (existsUnique_congr fun i => and_congr_right fun _ => ?_).2 (h.target j _ hy)
    rw [mem_smul_set_iff_inv_smul_mem, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul, inv_smul_smul]
  · rw [mem_smul_set_iff_inv_smul_mem] at hx
    obtain ⟨i, hi⟩ := h.cover _ hx
    exact ⟨i, mem_smul_set_iff_inv_smul_mem.2 hi⟩

theorem HasSolution.smul {B : Set Z} {good good' : Set Z → Prop} {m n : ℕ} (h : HasSolution Γ B good m n) (g : Γ)
    (hg : ∀ C, good C → good' (g • C)) : HasSolution Γ (g • B) good' m n := by
  obtain ⟨row, s, P, hP, hgood⟩ := h
  exact ⟨row, _, _, hP.smul g, fun i => ⟨(hgood i).1.smul_set, hg _ (hgood i).2⟩⟩

end Move

/-! ### The lower bounds in Theorem 1 -/

/-- **Theorem 1, the lower bound for real balls.** Let `B` be a ball of radius `r > 0` in a Euclidean space of
dimension `n ≥ 3`, open or closed or something between the two. Then `m ≥ 2` copies need at least `p(n, m)`
nonempty pieces with the property of Baire. All isometries are allowed. -/
theorem lower_bound_real {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : ball c r ⊆ B) (hB' : B ⊆ closedBall c r) :
    (pieceNumber n m : ℕ∞) ≤
      minPieces (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) B BaireMeasurableSet m := by
  refine le_minPieces fun k hk => ?_
  -- move the center to zero
  let g : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := IsometryEquiv.addRight (-c)
  have hg : ∀ x, x ∈ g • B ↔ x + c ∈ B := fun x => by
    rw [mem_smul_set_iff_inv_smul_mem]
    have h1 : g⁻¹ • x = x + c := by
      rw [inv_smul_eq_iff]
      change x = x + c + -c
      abel
    rw [h1]
  obtain ⟨row, s, P, hP, hgood⟩ := hk.smul (good' := BaireMeasurableSet) g fun C hC => by
    have h1 : g • C = g.symm ⁻¹' C := by
      ext x
      exact mem_smul_set_iff_inv_smul_mem
    rw [h1]
    exact hC.preimage g.symm.continuous g.symm.toHomeomorph.isOpenMap
  have h1 : ball 0 r ⊆ g • B := fun x hx => (hg x).2 (hB (by simpa using hx))
  have h2 : g • B ⊆ closedBall 0 r := fun x hx => by simpa using hB' ((hg x).1 hx)
  obtain ⟨W, hW⟩ := exists_openRows_of_baire hr h1 h2 hP fun i => (hgood i).2
  have h3 := hW.pieceNumber_le hr hP (h1 (mem_ball_self hr)) (by rwa [finrank_euclideanSpace_fin]) hm
  rw [finrank_euclideanSpace_fin, Nat.card_fin] at h3
  exact_mod_cast h3

/-- **The rational ball**: the points of norm less than `r` with rational coordinates. -/
def ratBall (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | (∀ i, ∃ q : ℚ, x i = q) ∧ ‖x‖ < r}

theorem ball_subset_closure_ratBall (n : ℕ) (r : ℝ) : ball 0 r ⊆ closure (ratBall n r) := by
  have h1 : DenseRange fun q : Fin n → ℚ => fun i => (q i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have h2 : DenseRange fun q : Fin n → ℚ => (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (q i : ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.surjective.denseRange.comp h1 (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  intro x hx
  refine mem_closure_iff.2 fun N hN hxN => ?_
  obtain ⟨q, hqN, hq⟩ := h2.exists_mem_open (hN.inter isOpen_ball) ⟨x, hxN, hx⟩
  exact ⟨_, hqN, fun i => ⟨q i, rfl⟩, mem_ball_zero_iff.1 hq⟩

/-- **Theorem 1, the lower bound for rational balls.** In the rational ball of radius `r > 0` in dimension `n ≥ 3`
at least `p(n, m)` nonempty relatively clopen pieces are needed for `m ≥ 2` copies. All isometries are allowed. -/
theorem lower_bound_rational {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    (pieceNumber n m : ℕ∞) ≤ minPieces (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) (ratBall n r)
      (fun C => IsClopen ((↑) ⁻¹' C : Set (ratBall n r))) m := by
  refine le_minPieces fun k hk => ?_
  obtain ⟨row, s, P, hP, hgood⟩ := hk
  have hB : ratBall n r ⊆ ball 0 r := fun x hx => mem_ball_zero_iff.2 hx.2
  obtain ⟨W, hW⟩ := exists_openRows_of_dense hr hB (ball_subset_closure_ratBall n r) hP fun i => by
      obtain ⟨O, hO, h1⟩ := isOpen_induced_iff.1 (hgood i).2.isOpen
      refine ⟨O, hO, ?_⟩
      ext x
      constructor
      · rintro ⟨hx, hxB⟩
        exact (Set.ext_iff.1 h1 ⟨x, hxB⟩).1 hx
      · intro hx
        exact ⟨(Set.ext_iff.1 h1 ⟨x, hP.subset i hx⟩).2 hx, hP.subset i hx⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ratBall n r := ⟨fun i => ⟨0, by simp⟩, by simpa using hr⟩
  have h3 := hW.pieceNumber_le hr hP h0 (by rwa [finrank_euclideanSpace_fin]) hm
  rw [finrank_euclideanSpace_fin, Nat.card_fin] at h3
  exact_mod_cast h3

end Paper4
