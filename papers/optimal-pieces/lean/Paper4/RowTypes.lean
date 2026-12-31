import Paper4.LowerBounds

/-!
# Paper 4: the three rows with three pieces (Section 9.9)

If there are only `4 m - 3` pieces, then there is a row with three central motions, a row with two and a row with one. In dimension
four such a list exists by Theorem 1. The displacement in the second row cannot be fixed by the rotation of this row, not even up
to a plane.
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι J : Type*} {r : ℝ} {row : ι → J} {s : ι → E ≃ᵢ E} {W : ι → Set E}

section Types

/-- A row of type A: three central motions. -/
structure TypeA (row : ι → J) (s : ι → E ≃ᵢ E) (j : J) (a : Fin 3 → ι) : Prop where
  mem : ∀ k, row (a k) = j
  inj : Function.Injective a
  all : ∀ i, row i = j → ∃ k, i = a k
  central : ∀ k, s (a k) 0 = 0

/-- A row of type B: two central motions `b₁`, `b₂` and one other motion `e`. -/
structure TypeB (row : ι → J) (s : ι → E ≃ᵢ E) (j : J) (b₁ b₂ e : ι) : Prop where
  mem₁ : row b₁ = j
  mem₂ : row b₂ = j
  mem : row e = j
  ne : b₁ ≠ b₂
  all : ∀ i, row i = j → i = b₁ ∨ i = b₂ ∨ i = e
  central₁ : s b₁ 0 = 0
  central₂ : s b₂ 0 = 0
  moved : s e 0 ≠ 0

/-- A row of type C: one central motion `c` and two other motions `p`, `q`. -/
structure TypeC (row : ι → J) (s : ι → E ≃ᵢ E) (j : J) (c p q : ι) : Prop where
  mem : row c = j
  mem₁ : row p = j
  mem₂ : row q = j
  ne : p ≠ q
  all : ∀ i, row i = j → i = c ∨ i = p ∨ i = q
  central : s c 0 = 0
  moved₁ : s p 0 ≠ 0
  moved₂ : s q 0 ≠ 0

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem injective_three {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Function.Injective ![x, y, z] := by
  intro k k' h
  fin_cases k <;> fin_cases k' <;>
    first
    | rfl
    | exact absurd h hxy
    | exact absurd h hxz
    | exact absurd h hyz
    | exact absurd h.symm hxy
    | exact absurd h.symm hxz
    | exact absurd h.symm hyz

variable [FiniteDimensional ℝ E]

/-- **The rows with three pieces.** With at most `4 m - 3` pieces there is a row of each type, and all other rows have more than three
pieces. -/
theorem OpenRows.exists_types [Finite ι] [Fintype J] [Nontrivial J] (h : OpenRows r row s W) (hr : 0 < r) (hE : 4 ≤ finrank ℝ E)
    (hA : ∀ j j', (∀ i, row i = j → s i 0 = 0) → (∀ i, row i = j' → s i 0 = 0) → j = j')
    (hcard : Nat.card ι + 3 ≤ 4 * Fintype.card J) : ∃ (jA jB jC : J) (a : Fin 3 → ι) (b₁ b₂ e c p q : ι),
      TypeA row s jA a ∧ TypeB row s jB b₁ b₂ e ∧ TypeC row s jC c p q ∧ jA ≠ jB ∧ jA ≠ jC ∧ jB ≠ jC ∧
        ∀ j, pieces row j = 3 → j = jA ∨ j = jB ∨ j = jC := by
  classical
  borelize E
  obtain ⟨h3, hz, hinj, -⟩ := h.short_rows hr (by omega) hA
  have hT := card_short_rows row h3
  set T : Finset J := Finset.univ.filter fun j => pieces row j = 3 with hTdef
  have hmem : ∀ j ∈ T, pieces row j = 3 := fun j hj => (Finset.mem_filter.1 hj).2
  -- the numbers of central motions are 1, 2 and 3
  have himage : T.image (centrals row s) = {1, 2, 3} := by
    refine Finset.eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨a1, a2⟩ := hz j (hmem j hj)
      have h7 : centrals row s j = 1 ∨ centrals row s j = 2 ∨ centrals row s j = 3 := by omega
      simpa using h7
    · rw [Finset.card_image_of_injOn fun j hj j' hj' hjj' => hinj hE j j' (hmem j hj) (hmem j' hj') hjj',
        show ({1, 2, 3} : Finset ℕ).card = 3 from rfl]
      omega
  have hex : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∃ j, pieces row j = 3 ∧ centrals row s j = n := by
    intro n hn
    rw [← himage] at hn
    obtain ⟨j, hj, hjn⟩ := Finset.mem_image.1 hn
    exact ⟨j, hmem j hj, hjn⟩
  obtain ⟨jC, hC, hC'⟩ := hex 1 (by simp)
  obtain ⟨jB, hB, hB'⟩ := hex 2 (by simp)
  obtain ⟨jA, hA, hA'⟩ := hex 3 (by simp)
  have oA : others row s jA = 0 := by
    have := pieces_eq row s jA
    omega
  have oB : others row s jB = 1 := by
    have := pieces_eq row s jB
    omega
  have oC : others row s jC = 2 := by
    have := pieces_eq row s jC
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, h1⟩ := ncard_eq_three.1 hA'
  obtain ⟨b₁, b₂, hb, h2⟩ := ncard_eq_two.1 hB'
  obtain ⟨e, h4⟩ := ncard_eq_one.1 oB
  obtain ⟨c, h5⟩ := ncard_eq_one.1 hC'
  obtain ⟨p, q, hpq, h6⟩ := ncard_eq_two.1 oC
  have mx : row x = jA ∧ s x 0 = 0 := by
    have : x ∈ {i | row i = jA ∧ s i 0 = 0} := h1 ▸ Or.inl rfl
    exact this
  have my : row y = jA ∧ s y 0 = 0 := by
    have : y ∈ {i | row i = jA ∧ s i 0 = 0} := h1 ▸ Or.inr (Or.inl rfl)
    exact this
  have mz : row z = jA ∧ s z 0 = 0 := by
    have : z ∈ {i | row i = jA ∧ s i 0 = 0} := h1 ▸ Or.inr (Or.inr rfl)
    exact this
  have mb₁ : row b₁ = jB ∧ s b₁ 0 = 0 := by
    have : b₁ ∈ {i | row i = jB ∧ s i 0 = 0} := h2 ▸ Or.inl rfl
    exact this
  have mb₂ : row b₂ = jB ∧ s b₂ 0 = 0 := by
    have : b₂ ∈ {i | row i = jB ∧ s i 0 = 0} := h2 ▸ Or.inr rfl
    exact this
  have me : row e = jB ∧ s e 0 ≠ 0 := by
    have : e ∈ {i | row i = jB ∧ s i 0 ≠ 0} := h4 ▸ rfl
    exact this
  have mc : row c = jC ∧ s c 0 = 0 := by
    have : c ∈ {i | row i = jC ∧ s i 0 = 0} := h5 ▸ rfl
    exact this
  have mp : row p = jC ∧ s p 0 ≠ 0 := by
    have : p ∈ {i | row i = jC ∧ s i 0 ≠ 0} := h6 ▸ Or.inl rfl
    exact this
  have mq : row q = jC ∧ s q 0 ≠ 0 := by
    have : q ∈ {i | row i = jC ∧ s i 0 ≠ 0} := h6 ▸ Or.inr rfl
    exact this
  refine ⟨jA, jB, jC, ![x, y, z], b₁, b₂, e, c, p, q, ⟨?_, ?_, fun i hi => ?_, ?_⟩, ⟨mb₁.1, mb₂.1, me.1, hb, fun i hi => ?_, mb₁.2, mb₂.2, me.2⟩,
    ⟨mc.1, mp.1, mq.1, hpq, fun i hi => ?_, mc.2, mp.2, mq.2⟩, ?_, ?_, ?_, fun j hj => ?_⟩
  · intro k
    fin_cases k
    exacts [mx.1, my.1, mz.1]
  · exact injective_three hxy hxz hyz
  · by_cases h0 : s i 0 = 0
    · have h7 : i ∈ {i | row i = jA ∧ s i 0 = 0} := ⟨hi, h0⟩
      rw [h1] at h7
      rcases h7 with h7 | h7 | h7
      exacts [⟨0, h7⟩, ⟨1, h7⟩, ⟨2, h7⟩]
    · rw [others, ncard_eq_zero (toFinite _)] at oA
      exact absurd (oA.le ⟨hi, h0⟩ : i ∈ (∅ : Set ι)) (notMem_empty i)
  · intro k
    fin_cases k
    exacts [mx.2, my.2, mz.2]
  · by_cases h0 : s i 0 = 0
    · have h7 : i ∈ {i | row i = jB ∧ s i 0 = 0} := ⟨hi, h0⟩
      rw [h2] at h7
      rcases h7 with h7 | h7
      exacts [Or.inl h7, Or.inr (Or.inl h7)]
    · have h7 : i ∈ {i | row i = jB ∧ s i 0 ≠ 0} := ⟨hi, h0⟩
      rw [h4] at h7
      exact Or.inr (Or.inr h7)
  · by_cases h0 : s i 0 = 0
    · have h7 : i ∈ {i | row i = jC ∧ s i 0 = 0} := ⟨hi, h0⟩
      rw [h5] at h7
      exact Or.inl h7
    · have h7 : i ∈ {i | row i = jC ∧ s i 0 ≠ 0} := ⟨hi, h0⟩
      rw [h6] at h7
      rcases h7 with h7 | h7
      exacts [Or.inr (Or.inl h7), Or.inr (Or.inr h7)]
  · rintro rfl
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega
  · obtain ⟨a1, a2⟩ := hz j hj
    have h7 : centrals row s j = 3 ∨ centrals row s j = 2 ∨ centrals row s j = 1 := by omega
    rcases h7 with h7 | h7 | h7
    · exact Or.inl (hinj hE j jA hj hA (h7.trans hA'.symm))
    · exact Or.inr (Or.inl (hinj hE j jB hj hB (h7.trans hB'.symm)))
    · exact Or.inr (Or.inr (hinj hE j jC hj hC (h7.trans hC'.symm)))

end Types

section Density

/-- Near points that the other motions of the row miss, the images of the allowed pieces are dense. -/
theorem OpenRows.allowed (h : OpenRows r row s W) {j : J} (K : Set ι) {N : Set E} (hN : IsOpen N) (hNb : N ⊆ ball 0 r)
    (hex : ∀ i, row i = j → i ∉ K → Disjoint N (s i '' W i)) : N ⊆ closure (⋃ i ∈ K, s i '' W i) := by
  refine subset_closure_of_disjoint (A := ⋃ i ∈ {i | row i = j ∧ i ∉ K}, s i '' W i) hN (fun y hy => ?_) ?_
  · refine closure_mono (iUnion₂_subset fun i hi z hz => ?_) (h.dense j (hNb hy))
    by_cases hK : i ∈ K
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hK, hz⟩)
    · exact Or.inl (mem_iUnion₂.2 ⟨i, ⟨hi, hK⟩, hz⟩)
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hy'
    exact (hex i hi.1 hi.2).le_bot ⟨hy, hz⟩

/-- A motion does not reach the points that the displaced ball misses. -/
theorem OpenRows.disjoint_missed (h : OpenRows r row s W) {i : ι} {N : Set E} (hN : ∀ y ∈ N, r < ‖y - s i 0‖) :
    Disjoint N (s i '' W i) := by
  rw [disjoint_left]
  rintro y hy ⟨z, hz, rfl⟩
  have h6 : s i z ∈ ball (s i 0) r := by
    rw [← (s i).image_ball]
    exact ⟨z, h.subset _ hz, rfl⟩
  rw [mem_ball, dist_eq_norm] at h6
  exact h6.not_gt (hN _ hy)

theorem norm_apply_sub (e : E ≃ᵢ E) (x v : E) : ‖e x - v‖ = ‖x - e.symm v‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← e.symm.dist_eq, e.symm_apply_apply]

/-- The pieces of a row of type B near points that the third motion misses. -/
theorem OpenRows.dense_typeB (h : OpenRows r row s W) {j : J} {b₁ b₂ e : ι} (hB : TypeB row s j b₁ b₂ e) {T : Set E} (hT : IsOpen T)
    (hTr : ∀ x ∈ T, ‖x‖ < r) (hTe : ∀ x ∈ T, r < ‖x - (s b₁).symm (s e 0)‖) :
    T ⊆ closure (W b₁ ∪ ((s b₁).trans (s b₂).symm) ⁻¹' W b₂) := by
  have h1 := h.allowed (j := j) {b₁, b₂} (N := (s b₁).symm ⁻¹' T) (hT.preimage (s b₁).symm.continuous) (fun y hy => by
    have h2 := hTr _ hy
    rwa [norm_of_central (symm_central hB.central₁), ← mem_ball_zero_iff] at h2) (fun i hi hiK => by
    rcases hB.all i hi with rfl | rfl | rfl
    · exact absurd (Or.inl rfl) hiK
    · exact absurd (Or.inr rfl) hiK
    · refine h.disjoint_missed fun y hy => ?_
      have h2 := hTe _ hy
      rwa [← norm_apply_sub, (s b₁).apply_symm_apply] at h2)
  intro x hx
  have h2 : s b₁ x ∈ (s b₁).symm ⁻¹' T := by
    rw [mem_preimage, (s b₁).symm_apply_apply]
    exact hx
  have h3 : x ∈ (s b₁).toHomeomorph ⁻¹' closure (⋃ i ∈ ({b₁, b₂} : Set ι), s i '' W i) := h1 h2
  rw [(s b₁).toHomeomorph.preimage_closure] at h3
  refine closure_mono ?_ h3
  intro z hz
  obtain ⟨i, hi, w, hw, hzw⟩ := mem_iUnion₂.1 hz
  rcases hi with rfl | rfl
  · left
    rw [← (s i).injective hzw]
    exact hw
  · right
    change (s i).symm (s b₁ z) ∈ W i
    have h7 : s b₁ z = s i w := hzw.symm
    rw [h7, (s i).symm_apply_apply]
    exact hw

/-- The central piece of a row of type C near points that the two other motions miss. -/
theorem OpenRows.dense_typeC (h : OpenRows r row s W) {j : J} {c p q : ι} (hC : TypeC row s j c p q) {T : Set E} (hT : IsOpen T)
    (hTr : ∀ x ∈ T, ‖x‖ < r) (hTp : ∀ x ∈ T, r < ‖x - (s c).symm (s p 0)‖) (hTq : ∀ x ∈ T, r < ‖x - (s c).symm (s q 0)‖) :
    T ⊆ closure (W c) := by
  have h1 := h.allowed (j := j) {c} (N := (s c).symm ⁻¹' T) (hT.preimage (s c).symm.continuous) (fun y hy => by
    have h2 := hTr _ hy
    rwa [norm_of_central (symm_central hC.central), ← mem_ball_zero_iff] at h2) (fun i hi hiK => by
    rcases hC.all i hi with rfl | rfl | rfl
    · exact absurd rfl hiK
    · refine h.disjoint_missed fun y hy => ?_
      have h2 := hTp _ hy
      rwa [← norm_apply_sub, (s c).apply_symm_apply] at h2
    · refine h.disjoint_missed fun y hy => ?_
      have h2 := hTq _ hy
      rwa [← norm_apply_sub, (s c).apply_symm_apply] at h2)
  intro x hx
  have h2 : s c x ∈ (s c).symm ⁻¹' T := by
    rw [mem_preimage, (s c).symm_apply_apply]
    exact hx
  have h3 : x ∈ (s c).toHomeomorph ⁻¹' closure (⋃ i ∈ ({c} : Set ι), s i '' W i) := h1 h2
  rw [(s c).toHomeomorph.preimage_closure] at h3
  refine closure_mono ?_ h3
  intro z hz
  obtain ⟨i, hi, w, hw, hzw⟩ := mem_iUnion₂.1 hz
  obtain rfl : i = c := hi
  rw [← (s i).injective hzw]
  exact hw

end Density

end Paper4
