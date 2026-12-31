import Paper4.CapCount

/-!
# Paper 4: comparing the two rotations (Section 6.3) and the expansion of the graph (Lemma 8)
-/

namespace Paper4

open MulAction FreeGroup

variable {J X : Type*} [MulAction (Rot J) X]

namespace CapSystem

variable {t : Equiv.Perm X} {U R C G : Set X} {κ : X → ℕ} {c : X} {L : ℕ}
  (h : CapSystem (J := J) t U R C G κ c L) {F₀ Y : Finset X} {F₁ : Finset (J × X)}
  (hY : ∀ x ∈ Y, x ∈ sources t U R C) (ht : ∀ y ∈ F₀, t.symm y ∈ sources t U R C → t.symm y ∈ Y)

include h hY ht

/-- If `y` belongs to `Y` and `(y, 0)` to the targets, then `t⁻¹ y` is a source and hence in `Y`, unless `t⁻¹ y` lies
in one of the reserved sets or outside of the ball. -/
theorem symm_mem {y : X} (hy : y ∈ Y) (hy0 : y ∈ F₀) (hG : y ∈ G ∨ rotB J • y = y) (h1 : t.symm y ∉ R)
    (h2 : t.symm y ∉ C) : t.symm y ∈ Y := by
  obtain ⟨u1, u2, u3, _⟩ := hY y hy
  exact ht y hy0 ⟨h.up y u1 u2 hG, h1, h2, by rw [Equiv.apply_symm_apply]; exact u3⟩

theorem symm_mem_of_fixed {y : X} (hy : y ∈ Y) (hy0 : y ∈ F₀) (hfix : rotB J • y = y) : t.symm y ∈ Y := by
  have h1 : ¬(t.symm y ∈ R ∨ t.symm y ∈ C) := fun h2 => by
    have := h.move_fix _ h2
    rw [Equiv.apply_symm_apply] at this
    exact this hfix
  push Not at h1
  exact h.symm_mem hY ht hy hy0 (Or.inr hfix) h1.1 h1.2

open Classical in
/-- **Points on the axis (inequality (34)).** -/
theorem card_fixed : (Y.filter fun y => rotB J • y = y).card ≤ (runEnds (rotB J) Y).card +
    ((Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∉ F₀).card + 1 := by
  set D := Y.filter fun y => rotB J • y = y ∧ y ∈ F₀ ∧ y ≠ t c with hD
  have h1 : D.card ≤ (runEnds (rotB J) Y).card := by
    have h2 : (D.image t.symm).card = D.card := Finset.card_image_of_injective _ t.symm.injective
    rw [← h2]
    refine card_le_ends (fun x hx => ?_) (fun x hx i hi => ?_) fun x hx x' hx' i hi => ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h3, h4, h5, _⟩ := Finset.mem_filter.1 hy
      exact h.symm_mem_of_fixed hY ht h3 h5 h4
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨_, h4, _, h6⟩ := Finset.mem_filter.1 hy
      by_contra h7
      exact h.axis y h4 h6 (h.inf _ i h7 hi)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨_, h4, _, h6⟩ := Finset.mem_filter.1 hy
      obtain ⟨_, h4', _, _⟩ := Finset.mem_filter.1 hy'
      rw [h.axis' y y' h4 h4' h6 i hi]
  have h2 : (Y.filter fun y => rotB J • y = y) ⊆
      (D ∪ (Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∉ F₀) ∪ {t c} := by
    intro y hy
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hy
    by_cases h5 : y = t c
    · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h5)
    · refine Finset.mem_union_left _ ?_
      by_cases h6 : y ∈ F₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h3, h4, h6, h5⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h3, ?_⟩, ?_⟩)
        · rw [h4]
          exact h3
        · rw [h4]
          exact h6
  have h3 := (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at h3
  omega

omit ht in
open Classical in
/-- **Overlap of `Y` with `t⁻¹ Y` (Lemma 5 for `b` and `t⁻¹ b t`).** -/
theorem card_overlap : (Y.filter fun y => rotB J • y ≠ y ∧ t.symm y ∈ Y).card ≤ 2 * (runEnds (rotB J) Y).card := by
  set T := Y.filter fun y => rotB J • y ≠ y ∧ t.symm y ∈ Y with hT
  have hcfix : ∀ x, rotB J • x = c → x = c := fun x hx => by
    have h1 := h.c_fix
    rw [← h1] at hx
    exact smul_left_cancel _ hx
  have h1 := h.two (Y.erase c) ((Y.image t.symm).erase c) ((runEnds (rotB J) Y).image t.symm)
    (Finset.notMem_erase _ _) (Finset.notMem_erase _ _) (fun x hx hx3 => ?_) (T.image t.symm) ?_ ?_
  · have h2 : (runEnds (rotB J) (Y.erase c)).card ≤ (runEnds (rotB J) Y).card := Finset.card_le_card fun x hx => by
      obtain ⟨h3, h4⟩ := mem_runEnds.1 hx
      obtain ⟨h5, h6⟩ := Finset.mem_erase.1 h3
      refine mem_runEnds.2 ⟨h6, fun h7 => h4 (Finset.mem_erase.2 ⟨fun h8 => h5 (hcfix x h8), h7⟩)⟩
    have h3 : ((runEnds (rotB J) Y).image t.symm).card ≤ (runEnds (rotB J) Y).card := Finset.card_image_le
    rw [Finset.card_image_of_injective _ t.symm.injective] at h1
    omega
  · obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h3
    rw [Equiv.apply_symm_apply]
    have h4 : rotB J • z ∈ Y := by
      by_contra h5
      exact hx3 (Finset.mem_image_of_mem _ (mem_runEnds.2 ⟨hz, h5⟩))
    refine Finset.mem_erase.2 ⟨fun h5 => h2 ?_, Finset.mem_image_of_mem _ h4⟩
    have h6 : rotB J • z = t c := by rw [← h5, Equiv.apply_symm_apply]
    have h7 := h.tc_fix
    rw [← h7] at h6
    rw [smul_left_cancel _ h6, Equiv.symm_apply_apply]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, h3, h4⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_erase.2 ⟨fun h5 => h3 ?_, h4⟩
    have h6 : y = t c := by rw [← h5, Equiv.apply_symm_apply]
    rw [h6]
    exact h.tc_fix
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_erase.2 ⟨fun h5 => h3 ?_, Finset.mem_image_of_mem _ h2⟩
    have h6 : y = t c := by rw [← h5, Equiv.apply_symm_apply]
    rw [h6]
    exact h.tc_fix

omit ht in
open Classical in
/-- **Points whose image under `t⁻¹` was reserved (statement (27)).** -/
theorem card_reserved : 100 * L * (Y.filter fun y => t.symm y ∈ R ∨ t.symm y ∈ C).card ≤
    100 * L * (runEnds (rotB J) Y).card + Y.card := by
  have h1 : Sparse (rotB J) (100 * L) {y | t.symm y ∈ R ∨ t.symm y ∈ C} Y := by
    intro y hy l h2 h3 h4
    exfalso
    have h5 := h.move _ _ hy h4 l h2 h3
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h5
    exact h5 rfl
  exact h1.card_le_ends fun y hy => Finset.mem_filter.1 hy

open Classical in
/-- **Points off the axis.** -/
theorem card_moving : ∃ g : ℕ, (Y.filter fun y => rotB J • y ≠ y).card ≤ L * (g + (runEnds (rotB J) Y).card) ∧
    100 * L * g ≤ 100 * L * (4 * (runEnds (rotB J) Y).card +
      ((Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∉ F₀).card) + Y.card := by
  set D := Y.filter fun y => rotB J • y ≠ y with hD
  refine ⟨(D.filter fun y => y ∈ G).card, card_le_mul_good (Finset.filter_subset _ _) (fun y _ => ?_)
    (fun y hy i hi => ?_), ?_⟩
  · obtain ⟨i, hi, h1⟩ := h.good y
    refine ⟨i, hi, ?_⟩
    exact h1
  · refine Finset.mem_filter.2 ⟨hi, fun h1 => (Finset.mem_filter.1 hy).2 ?_⟩
    rw [← mul_smul, ← pow_succ', pow_succ, mul_smul] at h1
    exact smul_left_cancel _ h1
  · set H := (Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∉ F₀ with hH
    set Q := Y.filter fun y => t.symm y ∈ R ∨ t.symm y ∈ C with hQ
    set T := Y.filter fun y => rotB J • y ≠ y ∧ t.symm y ∈ Y with hT
    have h1 : (D.filter fun y => y ∈ G) ⊆ ((runEnds (rotB J)⁻¹ Y ∪ H.image fun x => rotB J • x) ∪ Q) ∪ T := by
      intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hy
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
      by_cases h6 : (rotB J)⁻¹ • y ∈ Y
      · by_cases h7 : y ∈ F₀
        · by_cases h8 : t.symm y ∈ R ∨ t.symm y ∈ C
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h4, h8⟩))
          · push Not at h8
            exact Finset.mem_union_right _ (Finset.mem_filter.2
              ⟨h4, h5, h.symm_mem hY ht h4 h7 (Or.inl h3) h8.1 h8.2⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(rotB J)⁻¹ • y, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h6, ?_⟩, ?_⟩,
              smul_inv_smul _ _⟩)))
          · rw [smul_inv_smul]
            exact h4
          · rw [smul_inv_smul]
            exact h7
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_runEnds.2 ⟨h4, h6⟩)))
    have h2 := card_ends_inv (rotB J) Y
    have h3 : (H.image fun x => rotB J • x).card ≤ H.card := Finset.card_image_le
    have h4 : T.card ≤ 2 * (runEnds (rotB J) Y).card := h.card_overlap hY
    have h5 : 100 * L * Q.card ≤ 100 * L * (runEnds (rotB J) Y).card + Y.card := h.card_reserved hY
    have h6 : (D.filter fun y => y ∈ G).card ≤ (runEnds (rotB J) Y).card + H.card + Q.card + 2 * (runEnds (rotB J) Y).card := by
      refine (Finset.card_le_card h1).trans ?_
      have h7 := Finset.card_union_le ((runEnds (rotB J)⁻¹ Y ∪ H.image fun x => rotB J • x) ∪ Q) T
      have h8 := Finset.card_union_le (runEnds (rotB J)⁻¹ Y ∪ H.image fun x => rotB J • x) Q
      have h9 := Finset.card_union_le (runEnds (rotB J)⁻¹ Y) (H.image fun x => rotB J • x)
      omega
    calc 100 * L * (D.filter fun y => y ∈ G).card
        ≤ 100 * L * ((runEnds (rotB J) Y).card + H.card + Q.card + 2 * (runEnds (rotB J) Y).card) :=
          Nat.mul_le_mul_left _ h6
      _ = 100 * L * (3 * (runEnds (rotB J) Y).card + H.card) + 100 * L * Q.card := by ring
      _ ≤ 100 * L * (3 * (runEnds (rotB J) Y).card + H.card) + (100 * L * (runEnds (rotB J) Y).card + Y.card) :=
          Nat.add_le_add_left h5 _
      _ = _ := by ring

end CapSystem

/-- The arithmetic at the end of Section 6.3. -/
theorem count_arith {L ν k h p₀ p₁ q f₀ e e' e₁ e₂ g : ℕ} (hL : 1 ≤ L) (h1 : f₀ + h + k ≤ ν) (h2 : p₁ + 2 * q ≤ k)
    (h3 : 100 * L * (2 * p₀ + 2 * p₁) ≤ 100 * L * k + ν) (h4 : 100 * L * q ≤ 100 * L * e₂ + ν)
    (h5 : 100 * L * (2 * p₀) ≤ 100 * L * e₁ + ν) (h6 : e₁ + e₂ = k) (h7 : e ≤ k + h + 1) (h8 : e' ≤ L * (g + k))
    (h9 : 100 * L * g ≤ 100 * L * (4 * k + h) + ν) (h10 : e + e' = ν)
    (hf : (ν : ℝ) < (1 + 1 / (1200 * L)) * ((f₀ + p₀ + (p₁ + q) : ℕ) : ℝ)) :
    k = 0 ∧ h = 0 ∧ ν ≤ 1 ∧ e = ν ∧ ν ≠ 0 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set x : ℝ := ν / L with hx
  have hxL : L * x = ν := by rw [hx]; field_simp
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := div_nonneg hν hL0.le
  have hxν : x ≤ ν := by rw [hx]; exact div_le_self hν hL'
  have r1 : (f₀ + h + k : ℝ) ≤ ν := by exact_mod_cast h1
  have r2 : (p₁ + 2 * q : ℝ) ≤ k := by exact_mod_cast h2
  have r3 : (2 * p₀ + 2 * p₁ : ℝ) ≤ k + x / 100 := by
    have : (100 * L * (2 * p₀ + 2 * p₁) : ℝ) ≤ 100 * L * k + ν := by exact_mod_cast h3
    rw [← hxL] at this
    have h11 : (100 * L : ℝ) * (2 * p₀ + 2 * p₁) ≤ (100 * L) * (k + x / 100) := by linarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have r4 : (q : ℝ) ≤ e₂ + x / 100 := by
    have : (100 * L * q : ℝ) ≤ 100 * L * e₂ + ν := by exact_mod_cast h4
    rw [← hxL] at this
    have h11 : (100 * L : ℝ) * q ≤ (100 * L) * (e₂ + x / 100) := by linarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have r5 : (2 * p₀ : ℝ) ≤ e₁ + x / 100 := by
    have : (100 * L * (2 * p₀) : ℝ) ≤ 100 * L * e₁ + ν := by exact_mod_cast h5
    rw [← hxL] at this
    have h11 : (100 * L : ℝ) * (2 * p₀) ≤ (100 * L) * (e₁ + x / 100) := by linarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have r6 : (e₁ + e₂ : ℝ) = k := by exact_mod_cast h6
  have r7 : (e : ℝ) ≤ k + h + 1 := by exact_mod_cast h7
  have r8 : (e' : ℝ) ≤ L * (g + k) := by exact_mod_cast h8
  have r9 : (g : ℝ) ≤ 4 * k + h + x / 100 := by
    have : (100 * L * g : ℝ) ≤ 100 * L * (4 * k + h) + ν := by exact_mod_cast h9
    rw [← hxL] at this
    have h11 : (100 * L : ℝ) * g ≤ (100 * L) * (4 * k + h + x / 100) := by linarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have r10 : (e + e' : ℝ) = ν := by exact_mod_cast h10
  push_cast at hf
  set f : ℝ := f₀ + p₀ + (p₁ + q) with hfdef
  have hf0 : 0 ≤ f := by positivity
  -- the combination of the three bounds
  have s1 : 10 * f ≤ 10 * ν - 10 * h - k + 7 * x / 100 := by linarith
  have s2 : f ≤ 2 * ν := by
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have s3 : (1 / (1200 * L) : ℝ) * f ≤ x / 600 := by
    have h11 : (1 / (1200 * L) : ℝ) * f ≤ 1 / (1200 * L) * (2 * ν) := mul_le_mul_of_nonneg_left s2 (by positivity)
    have h12 : (1 / (1200 * L) : ℝ) * (2 * ν) = x / 600 := by
      rw [← hxL]
      field_simp
      ring
    linarith
  have s4 : (k + 10 * h : ℝ) < 9 * x / 100 := by linarith
  have s5 : L * (k : ℝ) + 10 * (L * h) ≤ 9 * ν / 100 := by
    have h11 := mul_le_mul_of_nonneg_left s4.le hL0.le
    have h12 : L * (9 * x / 100) = 9 * ν / 100 := by rw [← hxL]; ring
    rw [h12] at h11
    linarith
  have s6 : (k : ℝ) ≤ L * k := le_mul_of_one_le_left (Nat.cast_nonneg _) hL'
  have s7 : (h : ℝ) ≤ L * h := le_mul_of_one_le_left (Nat.cast_nonneg _) hL'
  have s8 : (L : ℝ) * (g + k) ≤ 5 * (L * k) + L * h + ν / 100 := by
    have h11 := mul_le_mul_of_nonneg_left r9 hL0.le
    have h12 : L * (4 * (k : ℝ) + h + x / 100) = 4 * (L * k) + L * h + ν / 100 := by rw [← hxL]; ring
    rw [h12] at h11
    linarith
  have hk0' : (0 : ℝ) ≤ L * h := by positivity
  have s9 : (ν : ℝ) < 3 := by linarith
  have s10 : (k + 10 * h : ℝ) < 1 := by linarith
  have hk : k = 0 := by
    by_contra h11
    have h12 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h11
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith
  have hh : h = 0 := by
    by_contra h11
    have h12 : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h11
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  subst hk
  subst hh
  have hg : g = 0 := by
    by_contra h11
    have h12 : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h11
    norm_num at r9
    linarith
  subst hg
  refine ⟨rfl, rfl, by omega, by omega, fun h11 => ?_⟩
  subst h11
  have h12 : f < 1 := by
    have h13 : x = 0 := by rw [hx]; simp
    rw [h13] at s1
    norm_num at s1
    linarith
  have h13 : f₀ + p₀ + (p₁ + q) = 0 := by
    have : ((f₀ + p₀ + (p₁ + q) : ℕ) : ℝ) < 1 := by push_cast; exact h12
    have h14 : f₀ + p₀ + (p₁ + q) < 1 := by exact_mod_cast this
    omega
  have h14 : f = 0 := by
    have : ((f₀ + p₀ + (p₁ + q) : ℕ) : ℝ) = 0 := by rw [h13]; norm_num
    push_cast at this
    exact this
  rw [h14] at hf
  norm_num at hf

namespace CapSystem

variable {t : Equiv.Perm X} {U R C G : Set X} {κ : X → ℕ} {c : X} {L : ℕ}

/-- **Lemma 8 (sets of targets).** Let `F₀` be a finite set of targets of row zero, `F₁` a finite set of targets of
the other rows, and `Y` a finite set that contains all their neighbors. Then `Y` is larger than `F₀` and `F₁` together
by a fixed factor. -/
theorem card_targets (h : CapSystem (J := J) t U R C G κ c L) {F₀ Y₀ : Finset X} {F₁ : Finset (J × X)}
    (hF₀ : ∀ y ∈ F₀, y ∈ U ∧ y ∉ R ∧ y ∉ C) (hF₁ : ∀ q ∈ F₁, q.2 ∈ U ∧ q.2 ∉ C)
    (h1 : ∀ y ∈ F₀, y ∈ sources t U R C → y ∈ Y₀)
    (hb : ∀ y ∈ F₀, (rotB J)⁻¹ • y ∈ sources t U R C → (rotB J)⁻¹ • y ∈ Y₀)
    (ht : ∀ y ∈ F₀, t.symm y ∈ sources t U R C → t.symm y ∈ Y₀)
    (hn : ∀ q ∈ F₁, ∀ i, srcOf q i ∈ sources t U R C → srcOf q i ∈ Y₀) :
    (1 + 1 / (1200 * L)) * ((F₀.card + F₁.card : ℕ) : ℝ) ≤ Y₀.card := by
  classical
  set Y := Y₀.filter fun x => x ∈ sources t U R C with hYdef
  have hY : ∀ x ∈ Y, x ∈ sources t U R C := fun x hx => (Finset.mem_filter.1 hx).2
  replace h1 : ∀ y ∈ F₀, y ∈ sources t U R C → y ∈ Y := fun y hy hs => Finset.mem_filter.2 ⟨h1 y hy hs, hs⟩
  replace hb : ∀ y ∈ F₀, (rotB J)⁻¹ • y ∈ sources t U R C → (rotB J)⁻¹ • y ∈ Y :=
    fun y hy hs => Finset.mem_filter.2 ⟨hb y hy hs, hs⟩
  replace ht : ∀ y ∈ F₀, t.symm y ∈ sources t U R C → t.symm y ∈ Y :=
    fun y hy hs => Finset.mem_filter.2 ⟨ht y hy hs, hs⟩
  replace hn : ∀ q ∈ F₁, ∀ i, srcOf q i ∈ sources t U R C → srcOf q i ∈ Y :=
    fun q hq i hs => Finset.mem_filter.2 ⟨hn q hq i hs, hs⟩
  have hle : (Y.card : ℝ) ≤ Y₀.card := by exact_mod_cast Finset.card_filter_le _ _
  refine le_trans ?_ hle
  by_contra hlt
  push Not at hlt
  have e1 := Finset.card_filter_add_card_filter_not (s := F₀) fun y => t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C
  have e2 := Finset.card_filter_add_card_filter_not (s := F₁) (Special (lost t R C))
  -- the bounds
  have a1 := h.card_zero_rest hF₀ h1 hb
  have a2 := h.card_rows hY hF₁ hn
  have a3 := h.card_zero_special hF₀ h1 hb ht
  have hA : RowApart J (lost t R C) := (h.apart_lost (by omega)).rowApart
  have a4 := two_mul_card_special hA (F := F₁) (Y := Y) fun q hq i hi => h.srcOf_mem hF₁ hn hq hi
  have hS := h.sparse hY
  have hS₀ : Sparse (rotB J) (100 * L) (nearZero J t C) Y := hS.mono Set.subset_union_left
  have a6 := hS₀.card_le
  have hL := h.L_pos
  have a7 := hS₀.card_ends_filter (by omega)
  have a8 := h.card_rows' hY hF₁ hn
  have a9 := Finset.card_filter_add_card_filter_not (s := runEnds (rotB J) Y)
    fun x => Near (rotB J) (100 * L) (nearZero J t C) Y x
  have a10 := h.card_fixed hY ht
  obtain ⟨g, a11, a12⟩ := h.card_moving hY ht
  have a13 := Finset.card_filter_add_card_filter_not (s := Y) fun y => rotB J • y = y
  -- the sources of the special targets are different
  have a14 : (Y.filter fun x => x ∈ nearZero J t C).card +
      (Y.filter fun x => ∃ q : J × X, ∃ i k, k ≠ i ∧ srcOf q i ∈ lost t R C ∧ x = srcOf q k).card ≤
      (Y.filter fun a => a ∈ nearZero J t C ∪ nearLost J t R C).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_union.1 hx with h2 | h2
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
        exact Finset.mem_filter.2 ⟨h3, Or.inl h4⟩
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
        exact Finset.mem_filter.2 ⟨h3, Or.inr h4⟩
    · rw [Finset.disjoint_left]
      intro x h2 h3
      refine h.not_mixed (l := 0) (by simp) (Finset.mem_filter.1 h3).2 ?_
      rw [zpow_zero, one_smul]
      exact (Finset.mem_filter.1 h2).2
  have a15 : 100 * L * (Y.filter fun a => a ∈ nearZero J t C ∪ nearLost J t R C).card ≤
      100 * L * (runEnds (rotB J) Y).card + Y.card :=
    hS.card_le_ends fun x hx => Finset.mem_filter.1 hx
  have b3 : 100 * L * (2 * (F₀.filter fun y => t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C).card +
      2 * (F₁.filter (Special (lost t R C))).card) ≤ 100 * L * (runEnds (rotB J) Y).card + Y.card :=
    (Nat.mul_le_mul_left _ ((Nat.add_le_add a3 a4).trans a14)).trans a15
  have b4 := (Nat.mul_le_mul_left (100 * L) a8).trans a7
  have b5 := (Nat.mul_le_mul_left (100 * L) a3).trans a6
  have hcard : F₀.card + F₁.card =
      (F₀.filter fun y => ¬ (t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C)).card +
      (F₀.filter fun y => t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C).card +
      ((F₁.filter (Special (lost t R C))).card + (F₁.filter fun q => ¬ Special (lost t R C) q).card) := by omega
  rw [hcard] at hlt
  obtain ⟨-, c2, c3, c4, c5⟩ := count_arith hL a1 a2 b3 b4 b5 a9 a10 a11 a12 a13 hlt
  -- only one point is left, and it lies on the axis
  have hone : Y.card = 1 := by omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hone
  have hyY : y ∈ Y := by rw [hy]; exact Finset.mem_singleton_self y
  have hfix : rotB J • y = y := by
    rw [hone] at c4
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 c4
    have h2 : z ∈ Y.filter fun y => rotB J • y = y := by rw [hz]; exact Finset.mem_singleton_self z
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
    rw [hy, Finset.mem_singleton] at h3
    rw [← h3]
    exact h4
  have hy0 : y ∈ F₀ := by
    by_contra h2
    have h3 : y ∈ (Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∉ F₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hyY, by rw [hfix]; exact hyY⟩, by rw [hfix]; exact h2⟩
    rw [Finset.card_eq_zero.1 c2] at h3
    exact absurd h3 (Finset.notMem_empty _)
  have h2 := h.symm_mem_of_fixed hY ht hyY hy0 hfix
  rw [hy, Finset.mem_singleton] at h2
  by_cases h3 : y = t c
  · rw [h3, Equiv.symm_apply_apply] at h2
    exact h.tc_ne h2.symm
  · refine h.axis y hfix h3 ?_
    rw [h2]
    exact hfix

end CapSystem

end Paper4
