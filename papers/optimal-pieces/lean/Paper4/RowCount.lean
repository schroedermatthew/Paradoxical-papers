import Paper4.Shell
import Paper4.Rows

/-!
# Paper 4: counting the rows (Sections 3.4 and 3.5)
-/

namespace Paper4

open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι J : Type*} {r : ℝ} {row : ι → J} {s : ι → E ≃ᵢ E} {W : ι → Set E}

/-- **Two rows of type B cannot coexist** (Section 3.4). In both rows `j true` and `j false` the pieces are
`b₁ t`, `b₂ t` with central motions and `e t` with another motion. -/
theorem OpenRows.not_two_pairs [MeasurableSpace E] [BorelSpace E] (h : OpenRows r row s W) (hr : 0 < r)
    (hE : 2 ≤ finrank ℝ E) {j : Bool → J}
    (hj : Function.Injective j) {b₁ b₂ e : Bool → ι} (h1 : ∀ t, row (b₁ t) = j t) (h2 : ∀ t, row (b₂ t) = j t)
    (h12 : ∀ t, b₁ t ≠ b₂ t) (c1 : ∀ t, s (b₁ t) 0 = 0) (c2 : ∀ t, s (b₂ t) 0 = 0) (he : ∀ t, s (e t) 0 ≠ 0)
    (hall : ∀ t i, row i = j t → i = b₁ t ∨ i = b₂ t ∨ i = e t) : False := by
  -- a thin shell
  obtain ⟨r', hr', hrr, hthin⟩ : ∃ r', 0 ≤ r' ∧ r' < r ∧ ∀ t, r ^ 2 - r' ^ 2 ≤ ‖s (e t) 0‖ ^ 2 := by
    have h3 : ∀ t, ∀ᶠ x : ℝ in 𝓝 r, r ^ 2 - x ^ 2 < ‖s (e t) 0‖ ^ 2 := fun t => by
      have h4 : Continuous fun x : ℝ => r ^ 2 - x ^ 2 := by fun_prop
      refine h4.continuousAt.eventually_lt continuousAt_const ?_
      rw [sub_self]
      exact pow_pos (norm_pos_iff.2 (he t)) 2
    obtain ⟨x, ⟨hx, hx0⟩, hxr⟩ := ((((eventually_all.2 h3).and (lt_mem_nhds hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio r))).exists
    exact ⟨x, hx0.le, hxr, fun t => (hx t).le⟩
  let D : Bool → Set E := fun t => s (b₁ t) ⁻¹' (missed (s (e t) 0) r ∩ shell E r' r)
  let c : Bool → E ≃ᵢ E := fun t => (s (b₁ t)).trans (s (b₂ t)).symm
  let M : Bool × Bool → Set E := fun p => W (cond p.2 (b₁ p.1) (b₂ p.1))
  have hrow : ∀ p : Bool × Bool, row (cond p.2 (b₁ p.1) (b₂ p.1)) = j p.1 := by
    rintro ⟨t, _ | _⟩
    exacts [h2 t, h1 t]
  have h3 := volume_le_of_open_marks (isOpen_shell r' r) (volume_shell_ne_top r' r) (c := c) (D := D) (M := M)
    (fun t x => by
      have h4 : ‖c t x‖ = ‖x‖ := by
        change ‖(s (b₂ t)).symm (s (b₁ t) x)‖ = ‖x‖
        rw [norm_of_central (symm_central (c2 t)), norm_of_central (c1 t)]
      change r' < ‖c t x‖ ∧ ‖c t x‖ < r ↔ _
      rw [h4]
      exact Iff.rfl)
    (fun t => ((isOpen_missed _ _).inter (isOpen_shell _ _)).preimage (s (b₁ t)).continuous)
    (fun t x hx => by
      have h4 := hx.2
      change r' < ‖s (b₁ t) x‖ ∧ ‖s (b₁ t) x‖ < r at h4
      rwa [norm_of_central (c1 t)] at h4)
    (fun p => h.isOpen _)
    (fun p q hpq => h.disjoint _ _ fun h4 => by
      have h5 : p.1 = q.1 := hj ((hrow p).symm.trans ((congrArg row h4).trans (hrow q)))
      obtain ⟨t, a⟩ := p
      obtain ⟨t', a'⟩ := q
      change t = t' at h5
      subst h5
      cases a <;> cases a'
      · exact hpq rfl
      · exact h12 t h4.symm
      · exact h12 t h4
      · exact hpq rfl)
    (fun t x hx => by
      -- only the two central motions reach the points that the displaced ball misses
      have h5 : missed (s (e t) 0) r ∩ shell E r' r ⊆
          closure (s (b₁ t) '' W (b₁ t) ∪ s (b₂ t) '' W (b₂ t)) := by
        refine subset_closure_of_disjoint (A := s (e t) '' W (e t))
          ((isOpen_missed _ _).inter (isOpen_shell _ _)) (fun y hy => ?_) (disjoint_left.2 ?_)
        · refine closure_mono (iUnion₂_subset fun i hi z hz => ?_) (h.dense (j t) (shell_subset_ball _ _ hy.2))
          rcases hall t i hi with rfl | rfl | rfl
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr hz)
          · exact Or.inl hz
        · rintro y ⟨hy, _⟩ ⟨z, hz, rfl⟩
          have h6 : s (e t) z ∈ ball (s (e t) 0) r := by
            rw [← (s (e t)).image_ball]
            exact ⟨z, h.subset _ hz, rfl⟩
          rw [mem_ball, dist_eq_norm] at h6
          exact h6.not_gt hy
      have h6 : x ∈ (s (b₁ t)).toHomeomorph ⁻¹' closure (s (b₁ t) '' W (b₁ t) ∪ s (b₂ t) '' W (b₂ t)) := h5 hx
      rw [(s (b₁ t)).toHomeomorph.preimage_closure] at h6
      refine closure_mono ?_ h6
      rintro z (⟨w, hw, hzw⟩ | ⟨w, hw, hzw⟩)
      · left
        rw [← (s (b₁ t)).injective hzw]
        exact hw
      · right
        change (s (b₂ t)).symm (s (b₁ t) z) ∈ W (b₂ t)
        have h7 : s (b₁ t) z = s (b₂ t) w := hzw.symm
        rw [h7, (s (b₂ t)).symm_apply_apply]
        exact hw)
  have h4 : ∀ t, volume (D t) = volume (missed (s (e t) 0) r ∩ shell E r' r) := fun t =>
    (measurePreserving_isometry _).measure_preimage
      ((isOpen_missed _ _).inter (isOpen_shell _ _)).measurableSet.nullMeasurableSet
  rw [Fintype.sum_bool, h4, h4] at h3
  have h5 := fun t => volume_shell_lt hE hr' hrr (he t) (hthin t)
  have h6 := ENNReal.add_lt_add (h5 true) (h5 false)
  rw [← mul_add, ← two_mul] at h6
  exact absurd (h6.trans_le (mul_le_mul_right h3 2)) (lt_irrefl _)

section Count

/-- The number of pieces in a row. -/
noncomputable def pieces (row : ι → J) (j : J) : ℕ := {i | row i = j}.ncard

/-- The number of central motions in a row. -/
noncomputable def centrals (row : ι → J) (s : ι → E ≃ᵢ E) (j : J) : ℕ := {i | row i = j ∧ s i 0 = 0}.ncard

/-- The number of other motions in a row. -/
noncomputable def others (row : ι → J) (s : ι → E ≃ᵢ E) (j : J) : ℕ := {i | row i = j ∧ s i 0 ≠ 0}.ncard

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pieces_eq [Finite ι] (row : ι → J) (s : ι → E ≃ᵢ E) (j : J) : pieces row j = centrals row s j + others row s j := by
  have h4 : Disjoint {i | row i = j ∧ s i 0 = 0} {i | row i = j ∧ s i 0 ≠ 0} :=
    disjoint_left.2 fun i hi hi' => hi'.2 hi.2
  rw [pieces, centrals, others, ← ncard_union_eq h4 (toFinite _) (toFinite _)]
  congr 1
  ext i
  by_cases h0 : s i 0 = 0 <;> simp [h0]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The rows with three pieces** (Section 3.5). Suppose that at most one row has central motions only. Then every row has at
least three pieces, and a row with three pieces has a central motion. In dimension four two rows with three pieces have different
numbers of central motions. In higher dimensions these numbers are not `1` and `2`. -/
theorem OpenRows.short_rows [Finite ι] [Nontrivial J] (h : OpenRows r row s W) (hr : 0 < r) (hE : 3 ≤ finrank ℝ E)
    (hA : ∀ j j', (∀ i, row i = j → s i 0 = 0) → (∀ i, row i = j' → s i 0 = 0) → j = j') :
    (∀ j, 3 ≤ pieces row j) ∧ (∀ j, pieces row j = 3 → 1 ≤ centrals row s j ∧ centrals row s j ≤ 3) ∧
      (4 ≤ finrank ℝ E → ∀ j j', pieces row j = 3 → pieces row j' = 3 → centrals row s j = centrals row s j' → j = j') ∧
      (5 ≤ finrank ℝ E → ∀ j j', pieces row j = 3 → pieces row j' = 3 → centrals row s j = 1 → centrals row s j' ≠ 2) := by
  have hne : ∀ j, ∃ i, row i = j ∧ (W i).Nonempty := by
    intro j
    obtain ⟨x, _, hx⟩ := mem_closure_iff.1 (h.dense j (mem_ball_self hr)) univ isOpen_univ (mem_univ _)
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨i, hi, hx.imp fun _ h => h.1⟩
  have h3 : ∀ j, 3 ≤ pieces row j := by
    intro j
    obtain ⟨j', hj'⟩ := exists_ne j
    obtain ⟨i', hi', hW⟩ := hne j'
    exact (h.three_le (by omega) (by rwa [hi']) hW).trans (ncard_le_ncard (fun i hi => hi.1) (toFinite _))
  -- a row with three pieces has a central motion
  have hz : ∀ j, pieces row j = 3 → 1 ≤ centrals row s j ∧ centrals row s j ≤ 3 ∧ others row s j = 3 - centrals row s j := by
    intro j h4
    obtain ⟨i, hi, hi0⟩ := h.exists_central hr (by omega) (j := j) (by
      change pieces row j ≤ _
      omega)
    have h5 : 0 < centrals row s j := (ncard_pos (toFinite _)).2 ⟨i, hi, hi0⟩
    have h6 := pieces_eq row s j
    omega
  -- a row with one central motion
  have hC : ∀ j j', j ≠ j' → centrals row s j' = 1 → finrank ℝ E < others row s j + centrals row s j * others row s j' := by
    intro j j' hjj hj'
    obtain ⟨c, hc⟩ := ncard_eq_one.1 hj'
    have hc' : row c = j' ∧ s c 0 = 0 := by
      have h4 : c ∈ {i | row i = j' ∧ s i 0 = 0} := by
        rw [hc]
        rfl
      exact h4
    refine h.not_two_rows hr (by omega) hjj hc'.1 hc'.2 fun i hi hi0 => ?_
    have h4 : i ∈ {i | row i = j' ∧ s i 0 = 0} := ⟨hi, hi0⟩
    rw [hc] at h4
    exact h4
  -- a row with two central motions and one other motion
  have hB : ∀ j j', j ≠ j' → centrals row s j = 2 → others row s j = 1 → centrals row s j' = 2 → others row s j' = 1 → False := by
    intro j j' hjj hz1 hu1 hz2 hu2
    let f : Bool → J := fun t => cond t j j'
    have hz3 : ∀ t, centrals row s (f t) = 2 := by
      rintro (_ | _)
      exacts [hz2, hz1]
    have hu3 : ∀ t, others row s (f t) = 1 := by
      rintro (_ | _)
      exacts [hu2, hu1]
    choose b₁ b₂ h12 hb using fun t => ncard_eq_two.1 (hz3 t)
    choose e he using fun t => ncard_eq_one.1 (hu3 t)
    have m1 : ∀ t, b₁ t ∈ {i | row i = f t ∧ s i 0 = 0} := fun t => by
      rw [hb]
      exact Or.inl rfl
    have m2 : ∀ t, b₂ t ∈ {i | row i = f t ∧ s i 0 = 0} := fun t => by
      rw [hb]
      exact Or.inr rfl
    have m3 : ∀ t, e t ∈ {i | row i = f t ∧ s i 0 ≠ 0} := fun t => by
      rw [he]
      rfl
    refine h.not_two_pairs hr (by omega) (j := f) ?_ (fun t => (m1 t).1) (fun t => (m2 t).1) h12 (fun t => (m1 t).2)
      (fun t => (m2 t).2) (fun t => (m3 t).2) fun t i hi => ?_
    · rintro (_ | _) (_ | _) h4
      · rfl
      · exact absurd h4.symm hjj
      · exact absurd h4 hjj
      · rfl
    · by_cases h0 : s i 0 = 0
      · have h4 : i ∈ {i | row i = f t ∧ s i 0 = 0} := ⟨hi, h0⟩
        rw [hb] at h4
        rcases h4 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (Or.inl h4)
      · have h4 : i ∈ {i | row i = f t ∧ s i 0 ≠ 0} := ⟨hi, h0⟩
        rw [he] at h4
        exact Or.inr (Or.inr h4)
  refine ⟨h3, fun j hj => ⟨(hz j hj).1, (hz j hj).2.1⟩, fun h4 j j' hj hj' hjj' => ?_, fun h5 j j' hj hj' h1 h2 => ?_⟩
  · by_contra hne
    obtain ⟨a1, a2, a3⟩ := hz j hj
    obtain ⟨b1, b2, b3⟩ := hz j' hj'
    have h6 : centrals row s j = 1 ∨ centrals row s j = 2 ∨ centrals row s j = 3 := by omega
    rcases h6 with h6 | h6 | h6
    · have h7 := hC j j' hne (by omega)
      rw [a3, b3, ← hjj', h6] at h7
      omega
    · exact hB j j' hne h6 (by omega) (by omega) (by omega)
    · refine hne (hA j j' (fun i hi => ?_) fun i hi => ?_)
      · by_contra h0
        have h7 : others row s j = 0 := by omega
        rw [others, ncard_eq_zero (toFinite _)] at h7
        exact (h7.le ⟨hi, h0⟩ : i ∈ (∅ : Set ι))
      · by_contra h0
        have h7 : others row s j' = 0 := by omega
        rw [others, ncard_eq_zero (toFinite _)] at h7
        exact (h7.le ⟨hi, h0⟩ : i ∈ (∅ : Set ι))
  · -- a row with one central motion and a row with two central motions cannot occur together
    have h8 := hC j' j (fun e => by rw [e, h1] at h2; omega) h1
    rw [(hz j hj).2.2, (hz j' hj').2.2, h1, h2] at h8
    omega

/-- If a row has four pieces unless it has three, then there are many rows with three pieces. -/
theorem card_short_rows [Finite ι] [Fintype J] [DecidableEq J] (row : ι → J) (h3 : ∀ j, 3 ≤ pieces row j) :
    4 * Fintype.card J ≤ Nat.card ι + (Finset.univ.filter fun j => pieces row j = 3).card := by
  have hsum : Nat.card ι = ∑ j, pieces row j := card_eq_sum_rows row
  rw [hsum, Finset.card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  have h4 := h3 j
  split_ifs with h5 <;> omega

/-- **Counting the rows** (Section 3.5). Suppose that at most one row has central motions only. Then there are at
least `3m` pieces, in dimension four at least `4m - 3`, and in higher dimensions at least `4m - 2`. -/
theorem OpenRows.count [Finite ι] [Fintype J] [Nontrivial J] (h : OpenRows r row s W) (hr : 0 < r)
    (hE : 3 ≤ finrank ℝ E)
    (hA : ∀ j j', (∀ i, row i = j → s i 0 = 0) → (∀ i, row i = j' → s i 0 = 0) → j = j') :
    3 * Fintype.card J ≤ Nat.card ι ∧ (4 ≤ finrank ℝ E → 4 * Fintype.card J ≤ Nat.card ι + 3) ∧
      (5 ≤ finrank ℝ E → 4 * Fintype.card J ≤ Nat.card ι + 2) := by
  classical
  obtain ⟨h3, hz, hinj, hno⟩ := h.short_rows hr hE hA
  have hT := card_short_rows row h3
  set T : Finset J := Finset.univ.filter fun j => pieces row j = 3 with hTdef
  have hmem : ∀ j ∈ T, pieces row j = 3 := fun j hj => (Finset.mem_filter.1 hj).2
  refine ⟨?_, fun h4 => ?_, fun h5 => ?_⟩
  · rw [show Nat.card ι = ∑ j, pieces row j from card_eq_sum_rows row, mul_comm, ← smul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => h3 j
  · have h6 : T.card ≤ ({1, 2, 3} : Finset ℕ).card :=
      Finset.card_le_card_of_injOn (centrals row s) (fun j hj => by
        obtain ⟨a1, a2⟩ := hz j (hmem j hj)
        have h7 : centrals row s j = 1 ∨ centrals row s j = 2 ∨ centrals row s j = 3 := by omega
        simpa using h7) fun j hj j' hj' hjj' => hinj h4 j j' (hmem j hj) (hmem j' hj') hjj'
    have h7 : ({1, 2, 3} : Finset ℕ).card = 3 := rfl
    omega
  · have h6 : (∀ j ∈ T, centrals row s j ≠ 1) ∨ ∀ j ∈ T, centrals row s j ≠ 2 := by
      by_contra! h7
      obtain ⟨⟨j', hj', hz1⟩, j, hj, hz2⟩ := h7
      exact hno h5 j' j (hmem j' hj') (hmem j hj) hz1 hz2
    have h7 : ∃ a b : ℕ, ∀ j ∈ T, centrals row s j = a ∨ centrals row s j = b := by
      rcases h6 with h6 | h6
      · refine ⟨2, 3, fun j hj => ?_⟩
        have h7 := h6 j hj
        have h8 := hz j (hmem j hj)
        omega
      · refine ⟨1, 3, fun j hj => ?_⟩
        have h7 := h6 j hj
        have h8 := hz j (hmem j hj)
        omega
    obtain ⟨a, b, hab⟩ := h7
    have h8 : T.card ≤ ({a, b} : Finset ℕ).card :=
      Finset.card_le_card_of_injOn (centrals row s) (fun j hj => by simpa using hab j hj)
        fun j hj j' hj' hjj' => hinj (by omega) j j' (hmem j hj) (hmem j' hj') hjj'
    have h9 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega

end Count

end Paper4
