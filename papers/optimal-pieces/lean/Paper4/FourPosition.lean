import Paper4.GeneralFour

/-!
# Paper 4: rotations in general position in dimension four

Close to every choice of the rotations, given by pairs of quaternions, and of the vector `e` there are choices for which the images
of `e` under any four different words of a finite set are linearly independent.
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- **General position.** A vector is zero if its images under four different words of `G` are perpendicular to `E`. -/
def FourGeneral {A : Type*} (V : A → 𝔽 ≃ₗᵢ[ℝ] 𝔽) (E : 𝔽) (G : Set (FreeGroup A)) : Prop :=
  ∀ w : Fin 4 → FreeGroup A, Function.Injective w → (∀ i, w i ∈ G) → ∀ z : 𝔽, (∀ i, ⟪FreeGroup.lift V (w i) z, E⟫ = 0) → z = 0

section Words

theorem emb4_rot4_inv {p : ℍ[ℝ] × ℍ[ℝ]} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (x : 𝔽) :
    emb4 ((rot4 p)⁻¹ x) = (‖p.1‖ * ‖p.2‖)⁻¹ • (star p.1 * emb4 x * p.2) := by
  obtain ⟨y, rfl⟩ := (rot4 p).surjective x
  have h3 : (rot4 p)⁻¹ (rot4 p y) = y := (rot4 p).symm_apply_apply y
  have n1 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have n2 : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 h2
  rw [h3, emb4_rot4 h1 h2, mul_smul_comm, smul_mul_assoc, smul_smul]
  have h4 : star p.1 * (p.1 * emb4 y * star p.2) * p.2 = (normSq p.1 * normSq p.2) • emb4 y := by
    calc star p.1 * (p.1 * emb4 y * star p.2) * p.2 = (star p.1 * p.1) * emb4 y * (star p.2 * p.2) := by simp only [mul_assoc]
      _ = (normSq p.1 * normSq p.2) • emb4 y := by
          rw [star_mul_self, star_mul_self, coe_mul_eq_smul, mul_coe_eq_smul, smul_smul, mul_comm]
  rw [h4, smul_smul, normSq_eq_norm_mul_self, normSq_eq_norm_mul_self]
  rw [show (‖p.1‖ * ‖p.2‖)⁻¹ * (‖p.1‖ * ‖p.2‖)⁻¹ * (‖p.1‖ * ‖p.1‖ * (‖p.2‖ * ‖p.2‖)) = 1 by field_simp, one_smul]

variable {A : Type*}

/-- A word of the rotations, written with quaternions. -/
theorem emb4_word {p : A → ℍ[ℝ] × ℍ[ℝ]} (hp : ∀ a, (p a).1 ≠ 0 ∧ (p a).2 ≠ 0) (x : 𝔽) : ∀ W : List (A × Bool),
    ∃ c : ℝ, c ≠ 0 ∧ emb4 (FreeGroup.lift (fun a => rot4 (p a)) (FreeGroup.mk W) x) =
      c • wv (fun a => (p a).1) (fun a => (p a).2) (emb4 x) W := by
  intro W
  induction W with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [← FreeGroup.one_eq_mk, _root_.map_one]
    simp [wv]
  | cons s W ih =>
    obtain ⟨c, hc, h1⟩ := ih
    obtain ⟨a, b⟩ := s
    obtain ⟨n1, n2⟩ := hp a
    have hd : (‖(p a).1‖ * ‖(p a).2‖)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 n1) (norm_ne_zero_iff.2 n2))
    refine ⟨(‖(p a).1‖ * ‖(p a).2‖)⁻¹ * c, mul_ne_zero hd hc, ?_⟩
    have h2 : FreeGroup.lift (fun a => rot4 (p a)) (FreeGroup.mk ((a, b) :: W)) x =
        (cond b (rot4 (p a)) (rot4 (p a))⁻¹ : 𝔽 ≃ₗᵢ[ℝ] 𝔽) (FreeGroup.lift (fun a => rot4 (p a)) (FreeGroup.mk W) x) := by
      rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons]
      rfl
    rw [h2, mul_smul]
    simp only [wv, List.map_cons, List.prod_cons, star_mul]
    cases b with
    | true =>
      rw [show (cond true (rot4 (p a)) (rot4 (p a))⁻¹ : 𝔽 ≃ₗᵢ[ℝ] 𝔽) = rot4 (p a) from rfl, emb4_rot4 n1 n2, h1, wv, mul_smul_comm,
        smul_mul_assoc]
      simp only [letG, if_true, mul_assoc]
    | false =>
      rw [show (cond false (rot4 (p a)) (rot4 (p a))⁻¹ : 𝔽 ≃ₗᵢ[ℝ] 𝔽) = (rot4 (p a))⁻¹ from rfl, emb4_rot4_inv n1 n2, h1, wv,
        mul_smul_comm, smul_mul_assoc]
      simp only [letG, Bool.false_eq_true, if_false, star_star, mul_assoc]

end Words

variable {A : Type*} [Fintype A]

/-- **General position is dense.** -/
theorem exists_fourGeneral (p₀ : A → ℍ[ℝ] × ℍ[ℝ]) (hp₀ : ∀ a, (p₀ a).1 ≠ 0 ∧ (p₀ a).2 ≠ 0) (E₀ : 𝔽) {ε : ℝ} (hε : 0 < ε)
    {G : Set (FreeGroup A)} (hG : G.Finite) : ∃ (p : A → ℍ[ℝ] × ℍ[ℝ]) (E : 𝔽), (∀ a, (p a).1 ≠ 0 ∧ (p a).2 ≠ 0) ∧
      (∀ a, ‖(p a).1 - (p₀ a).1‖ < ε ∧ ‖(p a).2 - (p₀ a).2‖ < ε) ∧ ‖E - E₀‖ < ε ∧ FourGeneral (fun a => rot4 (p a)) E G := by
  -- a bound that keeps the quaternions away from zero
  obtain ⟨δ, hδ, hδε, hδa⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ a, δ ≤ ‖(p₀ a).1‖ ∧ δ ≤ ‖(p₀ a).2‖ := by
    rcases isEmpty_or_nonempty A with hA | hA
    · exact ⟨ε, hε, le_rfl, fun a => (hA.false a).elim⟩
    · obtain ⟨a, ha⟩ := Finite.exists_min fun a => min ‖(p₀ a).1‖ ‖(p₀ a).2‖
      refine ⟨min ε (min ‖(p₀ a).1‖ ‖(p₀ a).2‖), lt_min hε (lt_min (norm_pos_iff.2 (hp₀ a).1) (norm_pos_iff.2 (hp₀ a).2)),
        min_le_left _ _, fun b => ⟨?_, ?_⟩⟩
      · exact (min_le_right _ _).trans ((ha b).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((ha b).trans (min_le_right _ _))
  -- the words that matter
  let 𝒲 : Set (Fin 4 → List (A × Bool)) := (fun w : Fin 4 → FreeGroup A => fun i => (w i)⁻¹.toWord) ''
    {w | Function.Injective w ∧ ∀ i, w i ∈ G}
  have hf : 𝒲.Finite := by
    refine Set.Finite.image _ ((Set.Finite.pi fun _ : Fin 4 => hG).subset fun w hw => ?_)
    exact fun i _ => hw.2 i
  have h𝒲 : ∀ W ∈ 𝒲, (∀ i, FreeGroup.IsReduced (W i)) ∧ Function.Injective W := by
    rintro _ ⟨w, ⟨h1, -⟩, rfl⟩
    exact ⟨fun i => FreeGroup.isReduced_toWord, fun i j h => h1 (inv_injective (FreeGroup.toWord_injective h))⟩
  let co : ℍ[ℝ] → Fin 4 → ℝ := fun q => ![q.re, q.imI, q.imJ, q.imK]
  let x₀ : Idx A → ℝ := Sum.elim (fun s => co (if s.2.1 then (p₀ s.1).1 else (p₀ s.1).2) s.2.2) E₀
  obtain ⟨x, hx, hdet⟩ := exists_quadDet_ne hf h𝒲 x₀ (ε := δ / 3) (by positivity)
  have hnear : ∀ (a : A) (b : Bool), ‖cQ x b a - (if b then (p₀ a).1 else (p₀ a).2)‖ < δ := by
    intro a b
    have h1 := norm_lt_of_coords (x := cQ x b a - (if b then (p₀ a).1 else (p₀ a).2)) (η := δ / 3) (hx (.inl (a, b, 0)))
      (hx (.inl (a, b, 1))) (hx (.inl (a, b, 2))) (hx (.inl (a, b, 3)))
    linarith
  let E : 𝔽 := !₂[x (.inr 0), x (.inr 1), x (.inr 2), x (.inr 3)]
  have hE : emb4 E = cE x := by ext <;> simp [emb4, E, cE]
  have hne : ∀ a, (cQ x true a ≠ 0) ∧ (cQ x false a ≠ 0) := fun a => by
    constructor
    · intro h1
      have h2 := hnear a true
      rw [h1, if_pos rfl, zero_sub, norm_neg] at h2
      exact absurd (hδa a).1 (not_le.2 h2)
    · intro h1
      have h2 := hnear a false
      rw [h1, if_neg (by simp), zero_sub, norm_neg] at h2
      exact absurd (hδa a).2 (not_le.2 h2)
  refine ⟨fun a => (cQ x true a, cQ x false a), E, hne, fun a => ⟨(hnear a true).trans_le hδε, (hnear a false).trans_le hδε⟩, ?_,
    fun w hw hwG z hz => ?_⟩
  · have h1 : ‖emb4 (E - E₀)‖ < 3 * (δ / 3) := norm_lt_of_coords (by simpa [emb4, E, x₀] using hx (.inr 0))
      (by simpa [emb4, E, x₀] using hx (.inr 1)) (by simpa [emb4, E, x₀] using hx (.inr 2)) (by simpa [emb4, E, x₀] using hx (.inr 3))
    rw [norm_emb4] at h1
    linarith
  · have h1 := hdet _ ⟨w, ⟨hw, hwG⟩, rfl⟩
    have h2 : ∀ i, (wv (cQ x true) (cQ x false) (cE x) (w i)⁻¹.toWord).re * z 0 + (wv (cQ x true) (cQ x false) (cE x) (w i)⁻¹.toWord).imI * z 1 +
        (wv (cQ x true) (cQ x false) (cE x) (w i)⁻¹.toWord).imJ * z 2 + (wv (cQ x true) (cQ x false) (cE x) (w i)⁻¹.toWord).imK * z 3 = 0 := by
      intro i
      obtain ⟨c, hc, h3⟩ := emb4_word (p := fun a => (cQ x true a, cQ x false a)) hne E (w i)⁻¹.toWord
      rw [FreeGroup.mk_toWord, _root_.map_inv, hE] at h3
      set V := FreeGroup.lift (fun a => rot4 (cQ x true a, cQ x false a)) (w i) with hV
      have h4 : ⟪z, V⁻¹ E⟫ = 0 := by
        rw [← hz i, ← V.inner_map_map z (V⁻¹ E)]
        congr 1
        exact V.apply_symm_apply E
      have h5 : V⁻¹ E = c • co4 (wv (cQ x true) (cQ x false) (cE x) (w i)⁻¹.toWord) := emb4_injective (by rw [h3, emb4_smul, emb4_co4])
      rw [h5, inner_smul_right] at h4
      have h6 := (mul_eq_zero.1 h4).resolve_left hc
      rw [PiLp.inner_apply, Fin.sum_univ_four] at h6
      simpa [co4] using h6
    have h3 : z.ofLp = 0 := by
      refine eq_zero_of_mulVec_eq_zero h1 ?_
      ext i
      simpa [mulVec, dotProduct, Fin.sum_univ_four] using h2 i
    ext i
    exact congrFun h3 i

end Paper4
