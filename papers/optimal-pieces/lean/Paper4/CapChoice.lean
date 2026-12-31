import Paper4.CapVerify

/-!
# Paper 4: the choice of the numbers (Sections 5.3 and 5.4)
-/

namespace Paper4

open FreeGroup
open scoped RealInnerProductSpace

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {α : Type*} {F : Set α} (hF : F.Finite) (f : α → ℝ) (hf : ∀ g ∈ F, 0 < f g) :
    ∃ ε > 0, ∀ g ∈ F, ε ≤ f g := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun g hg => absurd hg (Set.notMem_empty g)⟩
  | @insert a F _ _ ih =>
    obtain ⟨ε, hε, h⟩ := ih fun g hg => hf g (Set.mem_insert_of_mem _ hg)
    refine ⟨min ε (f a), lt_min hε (hf a (Set.mem_insert _ _)), fun g hg => ?_⟩
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h g hg)

namespace RotationData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : RotationData V}

/-- Quantitative form of (11) for one rotation. -/
theorem Good.exists_axis_bound (hS : S.Good) {g : FreeGroup Bool} (hg : g ∉ Subgroup.zpowers (of true)) :
    ∃ ε > 0, ∀ y, ε * ‖y‖ ≤ ‖S.b y - y‖ + ‖S.b (S.rot g y) - S.rot g y‖ := by
  let f₁ : V →ₗ[ℝ] V := S.b.toLinearEquiv.toLinearMap - LinearMap.id
  let f : V →ₗ[ℝ] V × V := f₁.prod (f₁.comp (S.rot g).toLinearEquiv.toLinearMap)
  have hf₁ : ∀ x, f₁ x = S.b x - x := fun _ => rfl
  have hf : ∀ x, f x = (S.b x - x, S.b (S.rot g x) - S.rot g x) := fun _ => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hf, Prod.mk_eq_zero] at hx
    by_contra h0
    exact hS.axis_inter hg h0 (sub_eq_zero.1 hx.1) (sub_eq_zero.1 hx.2)
  obtain ⟨K, hK, h⟩ := LinearMap.injective_iff_antilipschitz f |>.1 hinj
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK', fun y => ?_⟩
  have h1 := h.le_mul_dist y 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  have h2 : ‖f y‖ ≤ ‖S.b y - y‖ + ‖S.b (S.rot g y) - S.rot g y‖ := by
    rw [hf, Prod.norm_mk]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [inv_mul_le_iff₀ hK']
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hK'.le)

/-- Quantitative form of (11) for finitely many rotations. -/
theorem Good.exists_axis_bounds (hS : S.Good) {F : Set (FreeGroup Bool)} (hF : F.Finite) :
    ∃ ε > 0, ∀ g ∈ F, g ∉ Subgroup.zpowers (of true) →
      ∀ y, ε * ‖y‖ ≤ ‖S.b y - y‖ + ‖S.b (S.rot g y) - S.rot g y‖ := by
  classical
  have h1 : ∀ g : FreeGroup Bool, ∃ ε > 0, g ∉ Subgroup.zpowers (of true) →
      ∀ y, ε * ‖y‖ ≤ ‖S.b y - y‖ + ‖S.b (S.rot g y) - S.rot g y‖ := by
    intro g
    by_cases hg : g ∈ Subgroup.zpowers (of true)
    · exact ⟨1, one_pos, fun h => absurd hg h⟩
    · obtain ⟨ε, hε, h⟩ := hS.exists_axis_bound hg
      exact ⟨ε, hε, fun _ => h⟩
  choose e he h2 using h1
  obtain ⟨ε, hε, h3⟩ := exists_pos_forall_le hF e fun g _ => he g
  exact ⟨ε, hε, fun g hg hg' y => (mul_le_mul_of_nonneg_right (h3 g hg) (norm_nonneg y)).trans (h2 g hg' y)⟩

variable {J : Type*}

theorem Good.v_ne_zero (hS : S.Good) : S.v ≠ 0 := by
  intro h
  refine hS.z₀_ne ?_
  rw [z₀, h, map_zero, neg_zero, map_zero]

/-- **The choice of the numbers.** The numbers `L`, `κ`, `ε` and `δ` depend on the rotations. For all sufficiently small
`l > 0` the numbers `A = α₁`, `D = α₂` and `ρ` can be taken from whole intervals. The intervals for `α₁` and `α₂` are those of
Section 5.4, with `w = l v`. -/
theorem Good.exists_small (hS : S.Good) [Finite J] {w : Rot J →* FreeGroup Bool}
    (hw₀ : ∀ g, S.rot (w g) S.z₀ = S.z₀ → g = 1) (hw₁ : ∀ g, S.rot (w g) S.z₁ = S.z₁ → g = 1)
    (hw₂ : ∀ g, S.rot (w g) S.z₂ = S.z₂ → g = 1) {r : ℝ} (hr : 0 < r) :
    ∃ (L : ℕ) (κ ε δ l₀ : ℝ), 0 < κ ∧ 0 < δ ∧ 0 < l₀ ∧ ∀ l, 0 < l → l < l₀ → ∀ A D ρ,
      l * ‖S.v‖ ^ 2 / (2 * κ) < A → A < l * ‖S.v‖ ^ 2 / κ → ‖l • S.v‖ ^ 2 < D → D < 2 * ‖l • S.v‖ ^ 2 →
        0 < ρ → ρ < l * δ / 2 → Small S w L κ ε δ r l A D ρ := by
  obtain ⟨L, hL, κ, hκ, hgood⟩ := exists_good_directions hS.span
  -- the number `ε`
  let F : Set (FreeGroup Bool) := (w '' words J (200 * L + 6)) ∪ ({of false} ∪
    ((fun i : ℕ => (of false)⁻¹ * of true ^ (i : ℤ) * of false) '' Set.Iio (100 * L)))
  have hF : F.Finite := ((finite_words _).image _).union ((Set.finite_singleton _).union ((Set.finite_Iio _).image _))
  obtain ⟨ε, hε, hfar⟩ := hS.exists_axis_bounds hF
  -- the number `δ`
  have hpos : ∀ z : V, (∀ g, S.rot (w g) z = z → g = 1) →
      ∃ δ > 0, ∀ g ∈ words J (200 * L + 6), g ≠ 1 → δ ≤ ‖S.rot (w g) z - z‖ := by
    intro z hz
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le (F := {g | g ∈ words J (200 * L + 6) ∧ g ≠ 1})
      ((finite_words _).subset fun g hg => hg.1) (fun g => ‖S.rot (w g) z - z‖) fun g hg =>
        norm_pos_iff.2 (sub_ne_zero.2 fun h1 => hg.2 (hz g h1))
    exact ⟨δ, hδ, fun g hg hg' => h g ⟨hg, hg'⟩⟩
  obtain ⟨δ₀, hδ₀, h₀⟩ := hpos _ hw₀
  obtain ⟨δ₁, hδ₁, h₁⟩ := hpos _ hw₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := hpos _ hw₂
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_pos_forall_le (F := {i : ℕ | 0 < i ∧ i < 100 * L})
    ((Set.finite_Iio (100 * L)).subset fun i hi => hi.2) (fun i => ‖(S.b ^ i) S.v - S.v‖) fun i hi => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_)
      have h2 : S.b S.v = S.v := by
        refine hS.fix S.v i (by exact_mod_cast hi.1.ne') ?_
        rw [zpow_natCast, _root_.map_pow]
        exact h1
      exact hS.v_ne_zero (inner_self_eq_zero.1 (hS.perp _ h2))
  have hne : ∀ z : V, S.b z ≠ z → 0 < ‖z‖ := fun z hz => norm_pos_iff.2 fun h => hz (by rw [h, map_zero])
  let m : Fin 11 → ℝ := ![δ₀, δ₁, δ₂, δ₃, ‖S.z₀‖, ‖S.z₁‖, ‖S.z₂‖, |‖S.z₁‖ - ‖S.z₀‖|, |‖S.z₂‖ - ‖S.z₀‖|,
    |‖S.z₂‖ - ‖S.z₁‖|, ‖S.v‖]
  obtain ⟨δ, hδ, hm⟩ := exists_pos_forall_le (F := (Set.univ : Set (Fin 11))) Set.finite_univ m fun i _ => by
    fin_cases i
    · exact hδ₀
    · exact hδ₁
    · exact hδ₂
    · exact hδ₃
    · exact hne _ hS.z₀_ne
    · exact hne _ hS.z₁_ne
    · exact hne _ hS.z₂_ne
    · exact abs_pos.2 (sub_ne_zero.2 hS.norm₁)
    · exact abs_pos.2 (sub_ne_zero.2 hS.norm₂)
    · exact abs_pos.2 (sub_ne_zero.2 hS.norm₃)
    · exact norm_pos_iff.2 hS.v_ne_zero
  have m0 : δ ≤ δ₀ := hm 0 trivial
  have m1 : δ ≤ δ₁ := hm 1 trivial
  have m2 : δ ≤ δ₂ := hm 2 trivial
  have m3 : δ ≤ δ₃ := hm 3 trivial
  have hv := norm_nonneg S.v
  have hz₀ := norm_nonneg S.z₀
  have hz₁ := norm_nonneg S.z₁
  have hz₂ := norm_nonneg S.z₂
  set a : ℝ := ‖S.v‖ ^ 2 / κ with ha
  have ha0 : 0 ≤ a := by positivity
  set B₁ : ℝ := 4 * a + 8 * ‖S.v‖ + 1 with hB₁
  set B₂ : ℝ := 4 * (‖S.z₀‖ + ‖S.z₁‖ + ‖S.z₂‖ + δ + ‖S.v‖) + 1 with hB₂
  have hB₁0 : 0 < B₁ := by positivity
  have hB₂0 : 0 < B₂ := by positivity
  refine ⟨L, κ, ε, δ, min (ε * r / B₁) (r / B₂), hκ, hδ, by positivity, ?_⟩
  intro l hl hl0 A D ρ hA hA' hD hD' hρ hρ'
  have l1 : l * B₁ < ε * r := (lt_div_iff₀ hB₁0).1 (hl0.trans_le (min_le_left _ _))
  have l2 : l * B₂ < r := (lt_div_iff₀ hB₂0).1 (hl0.trans_le (min_le_right _ _))
  have lv : 0 ≤ l * ‖S.v‖ := by positivity
  have lz₀ : 0 ≤ l * ‖S.z₀‖ := by positivity
  have lz₁ : 0 ≤ l * ‖S.z₁‖ := by positivity
  have lz₂ : 0 ≤ l * ‖S.z₂‖ := by positivity
  have lδ : 0 < l * δ := by positivity
  have l1' : 4 * (l * a) + 8 * (l * ‖S.v‖) + l < ε * r := by
    rw [hB₁] at l1
    linarith
  have l2' : 4 * (l * ‖S.z₀‖ + l * ‖S.z₁‖ + l * ‖S.z₂‖ + l * δ + l * ‖S.v‖) + l < r := by
    rw [hB₂] at l2
    linarith
  have hA'' : A < l * a := by rwa [ha, ← mul_div_assoc]
  rw [norm_smul, Real.norm_of_nonneg hl.le] at hD hD'
  exact
    { L_pos := hL
      κ_pos := hκ
      good := hgood
      ε_pos := hε
      far := fun g hg hg' => hfar (w g) (Or.inl ⟨g, hg, rfl⟩) hg'
      far_τ := hfar (of false) (Or.inr (Or.inl rfl)) of_false_notMem
      far_conj := fun i hi hi' y => by
        have h4 := hfar _ (Or.inr (Or.inr ⟨i, hi', rfl⟩)) (conj_notMem' (by exact_mod_cast hi.ne')) y
        have h5 : S.rot ((of false)⁻¹ * of true ^ (i : ℤ) * of false) y = S.τ.symm ((S.b ^ i) (S.τ y)) := by
          rw [rot_mul_apply, rot_mul_apply, _root_.map_inv, zpow_natCast, _root_.map_pow]
          rfl
        rwa [h5] at h4
      δ_pos := hδ
      sep₀ := fun g hg hg' => m0.trans (h₀ g hg hg')
      sep₁ := fun g hg hg' => m1.trans (h₁ g hg hg')
      sep₂ := fun g hg hg' => m2.trans (h₂ g hg hg')
      norm₀ := hm 4 trivial
      norm₁ := hm 5 trivial
      norm₂ := hm 6 trivial
      diff₁ := hm 7 trivial
      diff₂ := hm 8 trivial
      diff₃ := hm 9 trivial
      norm_v := hm 10 trivial
      v_move := fun i hi hi' => m3.trans (h₃ i ⟨hi, hi'⟩)
      r_pos := hr
      l_pos := hl
      A_pos := lt_of_le_of_lt (by positivity) hA
      ρ_pos := hρ
      p₁ := by linarith
      p₂ := hD'
      centers := by
        simp only [norm_smul, Real.norm_of_nonneg hl.le]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      p₃ := by linarith
      p₄ := by linarith
      p₅ := by linarith
      p₆ := by linarith
      p₇ := by linarith
      p₈ := by rwa [← mul_pow]
      p₉ := by
        have h4 := (div_lt_iff₀ (show 0 < 2 * κ by positivity)).1 hA
        linarith }

end RotationData

end Paper4
