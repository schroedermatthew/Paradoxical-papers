import Paper4.CapSystem

/-!
# Paper 4: the count for finite sets of targets (Sections 6.2 and 6.3, Lemma 8)
-/

namespace Paper4

open MulAction FreeGroup

variable {J X : Type*} [MulAction (Rot J) X]

theorem Sparse.mono {Λ : Type*} [Group Λ] [MulAction Λ X] {b : Λ} {M : ℕ} {A A' : Set X} {Y : Finset X}
    (h : Sparse b M A Y) (hA : A' ⊆ A) : Sparse b M A' Y := fun a ha l h1 h2 h3 => h a (hA ha) l h1 h2 (hA h3)

namespace CapSystem

variable {t : Equiv.Perm X} {U R C G : Set X} {κ : X → ℕ} {c : X} {L : ℕ}
  (h : CapSystem (J := J) t U R C G κ c L) {F₀ Y : Finset X} {F₁ : Finset (J × X)}

section Rows

variable (hY : ∀ x ∈ Y, x ∈ sources t U R C) (hF₁ : ∀ q ∈ F₁, q.2 ∈ U ∧ q.2 ∉ C)
  (hn : ∀ q ∈ F₁, ∀ i, srcOf q i ∈ sources t U R C → srcOf q i ∈ Y)

include h hF₁ hn

theorem srcOf_mem {q : J × X} (hq : q ∈ F₁) {i : Fin 3} (hi : srcOf q i ∉ lost t R C) : srcOf q i ∈ Y := by
  refine hn q hq i ⟨h.inv_U _ _ (hF₁ q hq).1, fun h1 => hi (Or.inl h1), fun h1 => (hF₁ q hq).2 ?_,
    fun h1 => hi (Or.inr h1)⟩
  exact (h.inv_C' _ _).1 h1

include hY

open Classical in
/-- **First bound (inequality (29)).** -/
theorem card_rows : (F₁.filter (Special (lost t R C))).card + 2 * (F₁.filter fun q => ¬ Special (lost t R C) q).card ≤
    (runEnds (rotB J) Y).card := by
  have h1 := card_rows_le (X₀ := {x | x ∈ U ∧ x ∉ C})
    (fun g x hx => ⟨h.inv_U g x hx.1, fun h1 => hx.2 ((h.inv_C' g x).1 h1)⟩) (fun x hx => h.cyc x hx.1 hx.2)
    (Y := Y) (fun x hx => ⟨(hY x hx).1, (hY x hx).2.2.1⟩) hF₁ (D := edgesTo F₁ Y) fun p hp => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
      exact ⟨(Finset.mem_product.1 h2).1, h3⟩
  have h2 := edgesTo_filter F₁ Y (Special (lost t R C))
  have hA : RowApart J (lost t R C) := (h.apart_lost (by omega)).rowApart
  have h3 : 2 * (F₁.filter (Special (lost t R C))).card ≤ (edgesTo (F₁.filter (Special (lost t R C))) Y).card :=
    two_mul_card_le_edgesTo fun q hq i k hi hk => by
      have h4 := (Finset.mem_filter.1 hq).1
      exact lost_unique hA (by_contra fun h5 => hi (h.srcOf_mem hF₁ hn h4 h5))
        (by_contra fun h5 => hk (h.srcOf_mem hF₁ hn h4 h5))
  have h4 : 3 * (F₁.filter fun q => ¬ Special (lost t R C) q).card ≤
      (edgesTo (F₁.filter fun q => ¬ Special (lost t R C) q) Y).card :=
    three_mul_card_le_edgesTo fun q hq i => by
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hq
      exact h.srcOf_mem hF₁ hn h5 fun h7 => h6 ⟨i, h7⟩
  have h5 := Finset.card_filter_add_card_filter_not (s := F₁) (Special (lost t R C))
  omega

open Classical in
/-- **Second bound (inequality (31)).** Now the points near the special targets of row zero are left out. -/
theorem card_rows' : (F₁.filter fun q => ¬ Special (lost t R C) q).card ≤
    (runEnds (rotB J) (Y.filter fun x => ¬ Near (rotB J) (100 * L) (nearZero J t C) Y x)).card := by
  set Y' := Y.filter fun x => ¬ Near (rotB J) (100 * L) (nearZero J t C) Y x with hY'
  set F' := F₁.filter fun q => ¬ Special (lost t R C) q with hF'
  have h1 := card_rows_le (X₀ := {x | x ∈ U ∧ x ∉ C})
    (fun g x hx => ⟨h.inv_U g x hx.1, fun h1 => hx.2 ((h.inv_C' g x).1 h1)⟩) (fun x hx => h.cyc x hx.1 hx.2)
    (Y := Y') (fun x hx => by
      have h2 := hY x (Finset.mem_filter.1 hx).1
      exact ⟨h2.1, h2.2.2.1⟩) (F := F') (fun q hq => hF₁ q (Finset.mem_filter.1 hq).1)
    (D := edgesTo F' Y') fun p hp => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
      exact ⟨(Finset.mem_product.1 h2).1, h3⟩
  have h2 : 2 * F'.card ≤ (edgesTo F' Y').card := two_mul_card_le_edgesTo fun q hq i k hi hk => by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hq
    have h7 : ∀ l, srcOf q l ∉ Y' → Near (rotB J) (100 * L) (nearZero J t C) Y (srcOf q l) := fun l hl => by
      by_contra h8
      exact hl (Finset.mem_filter.2 ⟨h.srcOf_mem hF₁ hn h5 fun h9 => h6 ⟨l, h9⟩, h8⟩)
    exact h.near_unique (h7 i hi) (h7 k hk)
  omega

end Rows

section Zero

variable (hF₀ : ∀ y ∈ F₀, y ∈ U ∧ y ∉ R ∧ y ∉ C) (h1 : ∀ y ∈ F₀, y ∈ sources t U R C → y ∈ Y)
  (hb : ∀ y ∈ F₀, (rotB J)⁻¹ • y ∈ sources t U R C → (rotB J)⁻¹ • y ∈ Y)
  (ht : ∀ y ∈ F₀, t.symm y ∈ sources t U R C → t.symm y ∈ Y)

include h hF₀ h1 hb ht

open Classical in
/-- The sources of the special targets of row zero. -/
theorem card_zero_special : 2 * (F₀.filter fun y => t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C).card ≤
    (Y.filter fun x => x ∈ nearZero J t C).card := by
  have hne : ∀ y, t y ∈ C → t ((rotB J)⁻¹ • y) ∉ C := fun y h2 h3 => by
    have h4 : (rotB J ^ (-1 : ℤ)) = 1 := h.apart_0 _ (zpow_mem_words (by simp)) y h2 (by rw [zpow_neg_one]; exact h3)
    have := rotB_zpow_eq_one h4
    omega
  have hne2 : ∀ y y', t y ∈ C → t ((rotB J)⁻¹ • y') ∈ C → (rotB J)⁻¹ • y = y' → False := fun y y' h2 h3 h5 => by
    have h4 : (rotB J ^ (-2 : ℤ)) = 1 := by
      refine h.apart_0 _ (zpow_mem_words (by simp)) y h2 ?_
      rw [show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, zpow_neg_one, mul_smul, h5]
      exact h3
    have := rotB_zpow_eq_one h4
    omega
  let f : X × Bool → X := fun p => if p.2 = true then t.symm p.1 else if t p.1 ∈ C then (rotB J)⁻¹ • p.1 else p.1
  have hκ3 : ∀ y, (t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C) → κ (t.symm y) = 3 ∨ κ (t.symm y) = 4 := by
    rintro y (h2 | h2)
    · exact Or.inl (h.κ_1 _ (by rw [Equiv.apply_symm_apply]; exact h2))
    · exact Or.inr (h.κ_2 _ (by rw [Equiv.apply_symm_apply]; exact h2))
  have hκ2 : ∀ y, (t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C) → κ y = 2 := by
    rintro y (h2 | h2)
    · exact h.κ_0 _ h2
    · have := h.κ_0 _ h2
      rwa [h.inv_κ] at this
  have hf2 : ∀ y, κ (f (y, false)) = κ y := fun y => by
    simp only [f, Bool.false_eq_true, if_false]
    split_ifs
    · rw [h.inv_κ]
    · rfl
  have h2 : 2 * (F₀.filter fun y => t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C).card =
      ((F₀.filter fun y => t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C) ×ˢ (Finset.univ : Finset Bool)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [h2]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨y, e⟩ hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
    change y ∈ F₀ at h3
    obtain ⟨u1, u2, u3⟩ := hF₀ y h3
    refine Finset.mem_filter.2 ?_
    cases e
    · simp only [f, Bool.false_eq_true, if_false]
      split_ifs with h5
      · refine ⟨hb y h3 ⟨h.inv_U _ _ u1, fun h6 => u2 ((h.inv_R' y).1 h6), fun h6 => u3 ((h.inv_C' _ _).1 h6),
          hne y h5⟩, Or.inl ?_⟩
        rw [smul_inv_smul]
        exact h5
      · exact ⟨h1 y h3 ⟨u1, u2, u3, h5⟩, Or.inr (Or.inl (h4.resolve_left h5))⟩
    · simp only [f, if_true]
      have h5 := hκ3 y h4
      refine ⟨ht y h3 ⟨?_, fun h6 => ?_, fun h6 => ?_, by rw [Equiv.apply_symm_apply]; exact u3⟩, ?_⟩
      · rcases h4 with h6 | h6
        · exact h.sub_1 _ (by rw [Equiv.apply_symm_apply]; exact h6)
        · exact h.sub_2 _ (by rw [Equiv.apply_symm_apply]; exact h6)
      · rw [h.κ_R _ h6] at h5
        omega
      · rw [h.κ_C _ h6] at h5
        omega
      · rcases h4 with h6 | h6
        · exact Or.inr (Or.inr (Or.inl (by rw [Equiv.apply_symm_apply]; exact h6)))
        · exact Or.inr (Or.inr (Or.inr (by rw [Equiv.apply_symm_apply]; exact h6)))
  · rintro ⟨y, e⟩ hp ⟨y', e'⟩ hp' he
    have h4 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    have h4' := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2
    change t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C at h4
    change t y' ∈ C ∨ t ((rotB J)⁻¹ • y') ∈ C at h4'
    cases e <;> cases e'
    · simp only [f, Bool.false_eq_true, if_false] at he
      split_ifs at he with h5 h6 h6
      · rw [smul_left_cancel _ he]
      · exact (hne2 y y' h5 (h4'.resolve_left h6) he).elim
      · exact (hne2 y' y h6 (h4.resolve_left h5) he.symm).elim
      · rw [he]
    · exfalso
      have h5 := congrArg κ he
      rw [hf2, hκ2 y h4] at h5
      have h6 := hκ3 y' h4'
      simp only [f, if_true] at h5
      omega
    · exfalso
      have h5 := congrArg κ he
      rw [hf2, hκ2 y' h4'] at h5
      have h6 := hκ3 y h4
      simp only [f, if_true] at h5
      omega
    · simp only [f, if_true] at he
      rw [t.symm.injective he]

omit ht in
open Classical in
/-- **Links and targets of row zero.** -/
theorem card_zero_rest : (F₀.filter fun y => ¬ (t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C)).card +
    ((Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∉ F₀).card + (runEnds (rotB J) Y).card ≤ Y.card := by
  have h2 := card_links (rotB J) Y
  have h3 := Finset.card_filter_add_card_filter_not (s := Y.filter fun x => rotB J • x ∈ Y)
    fun x => rotB J • x ∈ F₀
  have h4 : (F₀.filter fun y => ¬ (t y ∈ C ∨ t ((rotB J)⁻¹ • y) ∈ C)).card ≤
      ((Y.filter fun x => rotB J • x ∈ Y).filter fun x => rotB J • x ∈ F₀).card := by
    refine Finset.card_le_card_of_injOn (fun y => (rotB J)⁻¹ • y) (fun y hy => ?_) fun y _ y' _ e =>
      smul_left_cancel _ e
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hy
    push Not at h6
    obtain ⟨u1, u2, u3⟩ := hF₀ y h5
    have h7 := h1 y h5 ⟨u1, u2, u3, h6.1⟩
    have h8 := hb y h5 ⟨h.inv_U _ _ u1, fun h6 => u2 ((h.inv_R' y).1 h6), fun h6 => u3 ((h.inv_C' _ _).1 h6), h6.2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h8, ?_⟩, ?_⟩
    · rw [smul_inv_smul]
      exact h7
    · rw [smul_inv_smul]
      exact h5
  omega

end Zero

end CapSystem

end Paper4
