import Paper4.GeneralFour

/-!
# Paper 4: general position in dimension three (Section 11.5)

The determinant of three rotated vectors is a polynomial with integer coefficients in the coordinates of the quaternions and of the
vectors. The explicit matrices of Lemma 11, now used on both sides, show that this polynomial is not zero: up to the sign the
determinant is a product of three determinants of two columns. So real data in general position are dense (`general_position`).
-/

namespace Paper4

open Quaternion Matrix Polynomial
open scoped Classical RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section Vandermonde

/-- **The determinant of three matrices `x x̂`** in the coordinates `x₀²`, `x₀ x₁`, `x₁²` is the product of the three determinants of two
columns `x`. This is Vandermonde's formula. -/
theorem det_columns {R : Type*} [CommRing R] (x : Fin 3 → Fin 2 → R) :
    (Matrix.of fun a => ![x a 0 * x a 0, x a 0 * x a 1, x a 1 * x a 1]).det = dt (x 0) (x 1) * dt (x 0) (x 2) * dt (x 1) (x 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, cons_val_zero, cons_val_one, cons_val, dt]
  ring

/-- The coordinates of a matrix `x x̂` and those of its quaternion differ by a linear map with the determinant `-2`. -/
theorem det_coordinates {R : Type*} [CommRing R] {i : R} (hi : i * i = -1) (a b c : Fin 3 → R) :
    (Matrix.of fun t => ![-b t - i * c t, i * a t, -b t + i * c t]).det = -2 * (Matrix.of fun t => ![a t, b t, c t]).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, cons_val_zero, cons_val_one, cons_val]
  linear_combination (2 * (a 0 * b 1 * c 2 - a 0 * c 1 * b 2 - b 0 * a 1 * c 2 + b 0 * c 1 * a 2 + c 0 * a 1 * b 2 -
    c 0 * b 1 * a 2)) * hi

end Vandermonde

section Pairs

variable {A I : Type*} {T : A × Bool → Matrix (Fin 2) (Fin 2) ℂ[X]} {ρ : A × Bool → ℂ} {σ : I → ℂ}

/-- **Two columns.** The images of the columns `(1, σ i)` under two different pairs of a reduced word and an index are independent. -/
theorem dt_columns_ne_zero (H : ∀ i, RootSystem T ρ (σ i) 1) (hσ : Function.Injective σ) : ∀ (W W' : List (A × Bool)) (i i' : I),
    FreeGroup.IsReduced W → FreeGroup.IsReduced W' → (W, i) ≠ (W', i') →
      dt (wvec T (colV (C (σ i))) W) (wvec T (colV (C (σ i'))) W') ≠ 0 := by
  -- different first letters give different lines at `X = 0`
  have hdiff : ∀ (W W' : List (A × Bool)) (i i' : I), FreeGroup.IsReduced W → FreeGroup.IsReduced W' →
      slope ρ (σ i) W ≠ slope ρ (σ i') W' → dt (wvec T (colV (C (σ i))) W) (wvec T (colV (C (σ i'))) W') ≠ 0 := by
    intro W W' i i' hW hW' hs h0
    obtain ⟨κ, hκ, h1⟩ := (H i).eval_wvec W hW
    obtain ⟨κ', hκ', h2⟩ := (H i').eval_wvec W' hW'
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    have f0 := congrFun h2 0
    have f1 := congrFun h2 1
    have h3 := congrArg (eval 0) h0
    simp only [colV, cons_val_zero, cons_val_one, smul_eq_mul, Pi.smul_apply] at e0 e1 f0 f1
    simp only [dt, eval_sub, eval_mul, eval_zero, colV] at h3
    rw [e0, e1, f0, f1] at h3
    exact mul_ne_zero (mul_ne_zero hκ hκ') (sub_ne_zero.2 hs.symm) (by linear_combination h3)
  intro W
  induction W with
  | nil =>
    intro W' i i' hW hW' hne
    refine hdiff _ _ _ _ hW hW' ?_
    rcases W' with - | ⟨t, W'⟩
    · exact fun h => hne (by rw [hσ h])
    · exact fun h => (H i).ne _ h.symm
  | cons s W ih =>
    intro W' i i' hW hW' hne
    rcases W' with - | ⟨t, W'⟩
    · exact hdiff _ _ _ _ hW hW' fun h => (H i').ne _ h
    by_cases hst : s = t
    · -- a common first letter contributes a factor `X`
      subst hst
      rw [wvec_cons, wvec_cons, dt_mulVec, (H i).det, pow_one]
      refine mul_ne_zero X_ne_zero (ih W' i i' (List.IsChain.tail hW) (List.IsChain.tail hW') fun h => hne ?_)
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1, h2]
    · exact hdiff _ _ _ _ hW hW' fun h => hst (not_eq_flip ((H i).inj h))

end Pairs

section Generic

variable {R S : Type*} [CommRing R] [CommRing S] {A I : Type*}

/-- The determinant of three rotated vectors. -/
def triDet (Q : A → ℍ[R]) (E : I → ℍ[R]) (W : Fin 3 → List (A × Bool) × I) : R :=
  (Matrix.of fun a => ![(wv Q Q (E (W a).2) (W a).1).imI, (wv Q Q (E (W a).2) (W a).1).imJ, (wv Q Q (E (W a).2) (W a).1).imK]).det

theorem map_triDet (f : R →+* S) (Q : A → ℍ[R]) (E : I → ℍ[R]) (W : Fin 3 → List (A × Bool) × I) :
    f (triDet Q E W) = triDet (fun a => mapH f (Q a)) (fun i => mapH f (E i)) W := by
  rw [triDet, triDet, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, of_apply, ← mapH_wv]
  fin_cases j <;> rfl

/-- The coordinates of the quaternions and of the vectors. -/
abbrev Idx3 (A I : Type*) := (A × Fin 4) ⊕ (I × Fin 3)

/-- The quaternions with given coordinates. -/
def cQ3 (x : Idx3 A I → R) (a : A) : ℍ[R] := ⟨x (.inl (a, 0)), x (.inl (a, 1)), x (.inl (a, 2)), x (.inl (a, 3))⟩

/-- The vectors with given coordinates. -/
def cE3 (x : Idx3 A I → R) (i : I) : ℍ[R] := ⟨0, x (.inr (i, 0)), x (.inr (i, 1)), x (.inr (i, 2))⟩

/-- The determinant as a polynomial with integer coefficients. -/
noncomputable def triPoly (W : Fin 3 → List (A × Bool) × I) : MvPolynomial (Idx3 A I) ℤ :=
  triDet (cQ3 MvPolynomial.X) (cE3 MvPolynomial.X) W

theorem eval_triPoly (x : Idx3 A I → R) (W : Fin 3 → List (A × Bool) × I) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (triPoly W) = triDet (cQ3 x) (cE3 x) W := by
  have h1 : ∀ a, mapH (MvPolynomial.eval₂Hom (Int.castRingHom R) x) (cQ3 MvPolynomial.X a) = cQ3 x a := fun a => by
    ext <;> simp [mapH, cQ3]
  have h2 : ∀ i, mapH (MvPolynomial.eval₂Hom (Int.castRingHom R) x) (cE3 MvPolynomial.X i) = cE3 x i := fun i => by
    ext <;> simp [mapH, cE3]
  rw [triPoly, map_triDet]
  simp only [h1, h2]

end Generic

section Explicit

variable {A I : Type*} [Fintype A] [Fintype I]

/-- **The polynomial of three different pairs is not zero.** -/
theorem triPoly_ne_zero {W : Fin 3 → List (A × Bool) × I} (hW : ∀ a, FreeGroup.IsReduced (W a).1) (hinj : Function.Injective W) :
    triPoly W ≠ 0 := by
  let e := Fintype.equivFin ((A × Bool) ⊕ I)
  let r : (A × Bool) ⊕ I → ℂ := fun s => ((e s : ℕ) : ℂ) + 1
  have hr : Function.Injective r := fun s s' h => e.injective (Fin.ext (by exact_mod_cast add_right_cancel h))
  let ρ : A × Bool → ℂ := fun s => r (.inl s)
  let σ : I → ℂ := fun i => r (.inr i)
  have hρ : Function.Injective ρ := fun s s' h => Sum.inl.inj (hr h)
  have hσ : Function.Injective σ := fun i i' h => Sum.inr.inj (hr h)
  have H : ∀ i, RootSystem (hypT ρ (X ^ 1)) ρ (σ i) 1 := fun i =>
    { rootSystem_hypT hρ (fun s => Nat.cast_add_one_ne_zero _) le_rfl with ne := fun s => hr.ne (by simp) }
  -- the quaternions of the matrices
  let Q : A → ℍ[ℂ[X]] := fun a => quatOf (hypT ρ (X ^ 1) (a, true))
  let E : I → ℍ[ℂ[X]] := fun i => quatOf (vecMulVec (colV (C (σ i))) (rowV (C (σ i))))
  let x : Idx3 A I → ℂ[X] := Sum.elim (fun s => ![(Q s.1).re, (Q s.1).imI, (Q s.1).imJ, (Q s.1).imK] s.2)
    fun s => ![(E s.1).imI, (E s.1).imJ, (E s.1).imK] s.2
  have hx1 : cQ3 x = Q := funext fun a => by ext1 <;> simp [cQ3, x]
  have hx2 : cE3 x = E := funext fun i => by
    ext1
    · simp [cE3, E, quatOf, vecMulVec_apply, colV, rowV]
    all_goals simp [cE3, x]
  let y : Fin 3 → Fin 2 → ℂ[X] := fun a => wvec (hypT ρ (X ^ 1)) (colV (C (σ (W a).2))) (W a).1
  have hmat : ∀ a, matH (C Complex.I) I_poly (wv Q Q (E (W a).2) (W a).1) = vecMulVec (y a) ![y a 1, -y a 0] := fun a => by
    rw [wv, _root_.map_mul, _root_.map_mul, matH_star, matH_word (H (W a).2).inv, matH_quatOf]
    exact wmat_eq (W a).1 (C (σ (W a).2)) (C (σ (W a).2))
  intro h0
  have h1 := eval_triPoly x W
  rw [h0, _root_.map_zero, hx1, hx2] at h1
  -- the coordinates of a matrix `y ŷ`
  have m : ∀ a i j, matH (C Complex.I) I_poly (wv Q Q (E (W a).2) (W a).1) i j = vecMulVec (y a) ![y a 1, -y a 0] i j := fun a i j => by
    rw [hmat]
  have e1 : ∀ a, y a 0 * y a 0 = -(wv Q Q (E (W a).2) (W a).1).imJ - C Complex.I * (wv Q Q (E (W a).2) (W a).1).imK := fun a => by
    have h3 := m a 0 1
    simp [matH, vecMulVec_apply] at h3
    linear_combination h3
  have e2 : ∀ a, y a 1 * y a 1 = -(wv Q Q (E (W a).2) (W a).1).imJ + C Complex.I * (wv Q Q (E (W a).2) (W a).1).imK := fun a => by
    have h3 := m a 1 0
    simp [matH, vecMulVec_apply] at h3
    linear_combination -h3
  have e3 : ∀ a, y a 0 * y a 1 = C Complex.I * (wv Q Q (E (W a).2) (W a).1).imI := fun a => by
    have h3 := m a 0 0
    have h4 := m a 1 1
    simp [matH, vecMulVec_apply] at h3 h4
    refine mul_left_cancel₀ (two_ne_zero (α := ℂ[X])) ?_
    linear_combination h4 - h3
  -- a change of coordinates gives the Vandermonde product
  have h2 : (Matrix.of fun a => ![y a 0 * y a 0, y a 0 * y a 1, y a 1 * y a 1]).det = -2 * triDet Q E W := by
    simp only [e1, e2, e3]
    exact det_coordinates I_poly _ _ _
  rw [← h1, mul_zero, det_columns] at h2
  have h3 : ∀ a b, a ≠ b → dt (y a) (y b) ≠ 0 := fun a b hab =>
    dt_columns_ne_zero H hσ _ _ _ _ (hW a) (hW b) fun h => hab (hinj h)
  exact mul_ne_zero (mul_ne_zero (h3 0 1 (by decide)) (h3 0 2 (by decide))) (h3 1 2 (by decide)) h2

/-- Close to every point there are coordinates for which finitely many determinants do not vanish. -/
theorem exists_triDet_ne {𝒲 : Set (Fin 3 → List (A × Bool) × I)} (hf : 𝒲.Finite)
    (h𝒲 : ∀ W ∈ 𝒲, (∀ a, FreeGroup.IsReduced (W a).1) ∧ Function.Injective W) (x₀ : Idx3 A I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Idx3 A I → ℝ, (∀ i, |x i - x₀ i| < ε) ∧ ∀ W ∈ 𝒲, triDet (cQ3 x) (cE3 x) W ≠ 0 := by
  let Pr : MvPolynomial (Idx3 A I) ℝ := ∏ W ∈ hf.toFinset, MvPolynomial.map (Int.castRingHom ℝ) (triPoly W)
  have h0 : Pr ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun W hW h1 => ?_
    obtain ⟨h2, h3⟩ := h𝒲 W (hf.mem_toFinset.1 hW)
    exact triPoly_ne_zero h2 h3 (MvPolynomial.map_injective _ (RingHom.injective_int _) (h1.trans (_root_.map_zero _).symm))
  by_contra hcon
  push Not at hcon
  refine h0 (MvPolynomial.funext_set (fun i => Set.Ioo (x₀ i - ε) (x₀ i + ε)) (fun i => Set.Ioo_infinite (by linarith)) fun x hx => ?_)
  obtain ⟨W, hW, h1⟩ := hcon x fun i => by
    have h2 := hx i (Set.mem_univ i)
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2]
  rw [_root_.map_zero, _root_.map_prod]
  refine Finset.prod_eq_zero (hf.mem_toFinset.2 hW) ?_
  rw [MvPolynomial.eval_map, ← h1, ← eval_triPoly]
  rfl

end Explicit

section Words

theorem emb3_rotQ_smul {q : ℍ[ℝ]} (hq : q ≠ 0) (x : 𝔼) : emb3 (rotQ q x) = (normSq q)⁻¹ • (q * emb3 x * star q) := by
  have h1 : normSq q ≠ 0 := normSq_ne_zero.2 hq
  rw [← emb3_rotQ hq, mul_assoc, self_mul_star, mul_coe_eq_smul, inv_smul_smul₀ h1]

theorem emb3_rotQ_inv {q : ℍ[ℝ]} (hq : q ≠ 0) (x : 𝔼) : emb3 ((rotQ q)⁻¹ x) = (normSq q)⁻¹ • (star q * emb3 x * q) := by
  have h1 : normSq q ≠ 0 := normSq_ne_zero.2 hq
  obtain ⟨y, rfl⟩ := (rotQ q).surjective x
  have h3 : (rotQ q)⁻¹ (rotQ q y) = y := (rotQ q).symm_apply_apply y
  rw [h3, mul_assoc, emb3_rotQ hq, ← mul_assoc, star_mul_self, coe_mul_eq_smul, inv_smul_smul₀ h1]

variable {A : Type*}

/-- A word of the rotations, written with quaternions. -/
theorem emb3_word {p : A → ℍ[ℝ]} (hp : ∀ a, p a ≠ 0) (x : 𝔼) : ∀ W : List (A × Bool), ∃ c : ℝ, c ≠ 0 ∧
    emb3 (FreeGroup.lift (fun a => rotQ (p a)) (FreeGroup.mk W) x) = c • wv p p (emb3 x) W := by
  intro W
  induction W with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [← FreeGroup.one_eq_mk, _root_.map_one]
    simp [wv]
  | cons s W ih =>
    obtain ⟨c, hc, h1⟩ := ih
    obtain ⟨a, b⟩ := s
    refine ⟨(normSq (p a))⁻¹ * c, mul_ne_zero (inv_ne_zero (normSq_ne_zero.2 (hp a))) hc, ?_⟩
    have h2 : FreeGroup.lift (fun a => rotQ (p a)) (FreeGroup.mk ((a, b) :: W)) x =
        (cond b (rotQ (p a)) (rotQ (p a))⁻¹ : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (FreeGroup.lift (fun a => rotQ (p a)) (FreeGroup.mk W) x) := by
      rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons]
      rfl
    rw [h2, mul_smul]
    simp only [wv, List.map_cons, List.prod_cons, star_mul]
    cases b with
    | true =>
      rw [show (cond true (rotQ (p a)) (rotQ (p a))⁻¹ : 𝔼 ≃ₗᵢ[ℝ] 𝔼) = rotQ (p a) from rfl, emb3_rotQ_smul (hp a), h1, wv,
        mul_smul_comm, smul_mul_assoc]
      simp only [letG, if_true, mul_assoc]
    | false =>
      rw [show (cond false (rotQ (p a)) (rotQ (p a))⁻¹ : 𝔼 ≃ₗᵢ[ℝ] 𝔼) = (rotQ (p a))⁻¹ from rfl, emb3_rotQ_inv (hp a), h1, wv,
        mul_smul_comm, smul_mul_assoc]
      simp only [letG, Bool.false_eq_true, if_false, star_star, mul_assoc]

end Words

variable {A I : Type*}

/-- **General position.** A vector is zero if three rotated copies `w z`, with words `w` in `G`, are perpendicular to vectors `E i`,
and the three pairs `(w, i)` are different. -/
def InGeneralPosition (V : A → 𝔼 ≃ₗᵢ[ℝ] 𝔼) (E : I → 𝔼) (G : Set (FreeGroup A)) : Prop :=
  ∀ (w : Fin 3 → FreeGroup A) (i : Fin 3 → I), Function.Injective (fun a => (w a, i a)) → (∀ a, w a ∈ G) → ∀ z : 𝔼,
    (∀ a, ⟪FreeGroup.lift V (w a) z, E (i a)⟫ = 0) → z = 0

variable [Fintype A] [Fintype I]

/-- **General position is dense.** -/
theorem general_position (Q : A → ℍ[ℝ]) (hQ : ∀ a, Q a ≠ 0) (E : I → 𝔼) {ε : ℝ} (hε : 0 < ε) {G : Set (FreeGroup A)} (hG : G.Finite) :
    ∃ (q : A → ℍ[ℝ]) (e : I → 𝔼), (∀ a, q a ≠ 0 ∧ ‖q a - Q a‖ < ε) ∧ (∀ i, ‖e i - E i‖ < ε) ∧
      InGeneralPosition (fun a => rotQ (q a)) e G := by
  -- a bound that keeps the quaternions away from zero
  obtain ⟨δ, hδ, hδε, hδa⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ a, δ ≤ ‖Q a‖ := by
    rcases isEmpty_or_nonempty A with hA | hA
    · exact ⟨ε, hε, le_rfl, fun a => (hA.false a).elim⟩
    · obtain ⟨a, ha⟩ := Finite.exists_min fun a => ‖Q a‖
      exact ⟨min ε ‖Q a‖, lt_min hε (norm_pos_iff.2 (hQ a)), min_le_left _ _, fun b => (min_le_right _ _).trans (ha b)⟩
  -- the words that matter
  let 𝒲 : Set (Fin 3 → List (A × Bool) × I) := (fun p : (Fin 3 → FreeGroup A) × (Fin 3 → I) => fun a => ((p.1 a)⁻¹.toWord, p.2 a)) ''
    {p | Function.Injective (fun a => (p.1 a, p.2 a)) ∧ ∀ a, p.1 a ∈ G}
  have hf : 𝒲.Finite := by
    refine Set.Finite.image _ (((Set.Finite.pi fun _ : Fin 3 => hG).prod (Set.finite_univ (α := Fin 3 → I))).subset fun p hp => ?_)
    exact ⟨fun i _ => hp.2 i, Set.mem_univ _⟩
  have h𝒲 : ∀ W ∈ 𝒲, (∀ a, FreeGroup.IsReduced (W a).1) ∧ Function.Injective W := by
    rintro _ ⟨p, ⟨h1, -⟩, rfl⟩
    refine ⟨fun a => FreeGroup.isReduced_toWord, fun a b h => h1 ?_⟩
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    exact Prod.ext (inv_injective (FreeGroup.toWord_injective h2)) h3
  let x₀ : Idx3 A I → ℝ := Sum.elim (fun s => ![(Q s.1).re, (Q s.1).imI, (Q s.1).imJ, (Q s.1).imK] s.2) fun s => E s.1 s.2
  obtain ⟨x, hx, hdet⟩ := exists_triDet_ne hf h𝒲 x₀ (ε := δ / 3) (by positivity)
  have hnear : ∀ a, ‖cQ3 x a - Q a‖ < δ := by
    intro a
    have h1 := norm_lt_of_coords (x := cQ3 x a - Q a) (η := δ / 3) (hx (.inl (a, 0))) (hx (.inl (a, 1))) (hx (.inl (a, 2)))
      (hx (.inl (a, 3)))
    linarith
  let e : I → 𝔼 := fun i => !₂[x (.inr (i, 0)), x (.inr (i, 1)), x (.inr (i, 2))]
  have he : ∀ i, emb3 (e i) = cE3 x i := fun i => by ext <;> simp [emb3, e, cE3]
  have hne : ∀ a, cQ3 x a ≠ 0 := fun a h1 => by
    have h2 := hnear a
    rw [h1, zero_sub, norm_neg] at h2
    exact absurd (hδa a) (not_le.2 h2)
  refine ⟨cQ3 x, e, fun a => ⟨hne a, (hnear a).trans_le hδε⟩, fun i => ?_, fun w i hw hwG z hz => ?_⟩
  · have h0 : |(0 : ℝ)| < δ / 3 := by
      rw [abs_zero]
      positivity
    have h1 : ‖emb3 (e i - E i)‖ < 3 * (δ / 3) := norm_lt_of_coords (by simpa [emb3] using h0)
      (by simpa [emb3, e, x₀] using hx (.inr (i, 0))) (by simpa [emb3, e, x₀] using hx (.inr (i, 1)))
      (by simpa [emb3, e, x₀] using hx (.inr (i, 2)))
    rw [norm_emb3] at h1
    linarith
  · have h1 := hdet _ ⟨(w, i), ⟨hw, hwG⟩, rfl⟩
    have h2 : ∀ a, (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imI * z 0 +
        (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imJ * z 1 + (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imK * z 2 = 0 := by
      intro a
      obtain ⟨c, hc, h3⟩ := emb3_word hne (e (i a)) (w a)⁻¹.toWord
      rw [FreeGroup.mk_toWord, _root_.map_inv, he] at h3
      set V := FreeGroup.lift (fun a => rotQ (cQ3 x a)) (w a) with hV
      have h4 : ⟪z, V⁻¹ (e (i a))⟫ = 0 := by
        rw [← hz a, ← V.inner_map_map z (V⁻¹ (e (i a)))]
        congr 1
        exact V.apply_symm_apply (e (i a))
      have e0 : (V⁻¹ (e (i a))) 0 = c * (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imI := congrArg QuaternionAlgebra.imI h3
      have e1 : (V⁻¹ (e (i a))) 1 = c * (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imJ := congrArg QuaternionAlgebra.imJ h3
      have e2 : (V⁻¹ (e (i a))) 2 = c * (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imK := congrArg QuaternionAlgebra.imK h3
      rw [PiLp.inner_apply, Fin.sum_univ_three, e0, e1, e2] at h4
      have h5 : c * ((wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imI * z 0 +
          (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imJ * z 1 +
          (wv (cQ3 x) (cQ3 x) (cE3 x (i a)) (w a)⁻¹.toWord).imK * z 2) = 0 := by
        simp only [RCLike.inner_apply, conj_trivial] at h4
        linear_combination h4
      exact (mul_eq_zero.1 h5).resolve_left hc
    have h3 : z.ofLp = 0 := by
      refine eq_zero_of_mulVec_eq_zero h1 ?_
      ext a
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using h2 a
    ext a
    exact congrFun h3 a

end Paper4
