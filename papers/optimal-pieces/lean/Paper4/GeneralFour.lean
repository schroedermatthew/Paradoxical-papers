import Paper4.FourWords
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Paper 4: general position in four dimensions (Lemma 11)

The determinant of the four images of a vector is a polynomial with integer coefficients in the coordinates of the quaternions and
of the vector. The explicit matrices show that this polynomial is not zero. So real data in general position are dense
(`exists_fourGeneral`).
-/

namespace Paper4

open Quaternion Matrix Polynomial
open scoped Classical RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Generic

variable {R S : Type*} [CommRing R] [CommRing S] {A : Type*}

/-- The quaternion of a letter or of an inverse letter. -/
def letG (q : A → ℍ[R]) (s : A × Bool) : ℍ[R] := if s.2 then q s.1 else star (q s.1)

/-- The image of `E` under a word with quaternions `Q` on the left and `P` on the right, up to a factor. -/
def wv (Q P : A → ℍ[R]) (E : ℍ[R]) (W : List (A × Bool)) : ℍ[R] := (W.map (letG Q)).prod * E * star (W.map (letG P)).prod

/-- The determinant of four images. -/
def quadDet (Q P : A → ℍ[R]) (E : ℍ[R]) (W : Fin 4 → List (A × Bool)) : R :=
  (Matrix.of fun i => ![(wv Q P E (W i)).re, (wv Q P E (W i)).imI, (wv Q P E (W i)).imJ, (wv Q P E (W i)).imK]).det

theorem mapH_star (f : R →+* S) (X : ℍ[R]) : mapH f (star X) = star (mapH f X) := by ext <;> simp [mapH]

theorem mapH_wv (f : R →+* S) (Q P : A → ℍ[R]) (E : ℍ[R]) (W : List (A × Bool)) :
    mapH f (wv Q P E W) = wv (fun a => mapH f (Q a)) (fun a => mapH f (P a)) (mapH f E) W := by
  have h1 : ∀ q : A → ℍ[R], mapH f (W.map (letG q)).prod = (W.map (letG fun a => mapH f (q a))).prod := by
    intro q
    rw [_root_.map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
    obtain ⟨a, b⟩ := s
    cases b
    · exact mapH_star f (q a)
    · rfl
  rw [wv, wv, _root_.map_mul, _root_.map_mul, mapH_star, h1, h1]

theorem map_quadDet (f : R →+* S) (Q P : A → ℍ[R]) (E : ℍ[R]) (W : Fin 4 → List (A × Bool)) :
    f (quadDet Q P E W) = quadDet (fun a => mapH f (Q a)) (fun a => mapH f (P a)) (mapH f E) W := by
  rw [quadDet, quadDet, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, of_apply, ← mapH_wv]
  fin_cases j <;> rfl

/-- The coordinates of the quaternions and of the vector. -/
abbrev Idx (A : Type*) := (A × Bool × Fin 4) ⊕ Fin 4

/-- The quaternions with given coordinates. -/
def cQ (x : Idx A → R) (b : Bool) (a : A) : ℍ[R] := ⟨x (.inl (a, b, 0)), x (.inl (a, b, 1)), x (.inl (a, b, 2)), x (.inl (a, b, 3))⟩

/-- The vector with given coordinates. -/
def cE (x : Idx A → R) : ℍ[R] := ⟨x (.inr 0), x (.inr 1), x (.inr 2), x (.inr 3)⟩

/-- The determinant as a polynomial with integer coefficients. -/
noncomputable def quadPoly (W : Fin 4 → List (A × Bool)) : MvPolynomial (Idx A) ℤ :=
  quadDet (cQ MvPolynomial.X true) (cQ MvPolynomial.X false) (cE MvPolynomial.X) W

theorem eval_quadPoly (x : Idx A → R) (W : Fin 4 → List (A × Bool)) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x (quadPoly W) = quadDet (cQ x true) (cQ x false) (cE x) W := by
  have h1 : ∀ b a, mapH (MvPolynomial.eval₂Hom (Int.castRingHom R) x) (cQ MvPolynomial.X b a) = cQ x b a := fun b a => by
    ext <;> simp [mapH, cQ]
  have h2 : mapH (MvPolynomial.eval₂Hom (Int.castRingHom R) x) (cE MvPolynomial.X) = cE x := by
    ext <;> simp [mapH, cE]
  rw [quadPoly, map_quadDet, h2]
  simp only [h1]

theorem matH_star {i₀ : R} (hi : i₀ * i₀ = -1) (X : ℍ[R]) : matH i₀ hi (star X) = (matH i₀ hi X).adjugate := by
  rw [adjugate_fin_two]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [matH] <;> ring

theorem matH_smul {i₀ : R} (hi : i₀ * i₀ = -1) (c : R) (X : ℍ[R]) : matH i₀ hi (c • X) = c • matH i₀ hi X := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [matH] <;> ring

end Generic

section Explicit

theorem I_poly : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by rw [← C_mul, Complex.I_mul_I, C_neg, C_1]

/-- The quaternion of a matrix. -/
noncomputable def quatOf (N : Matrix (Fin 2) (Fin 2) ℂ[X]) : ℍ[ℂ[X]] :=
  ⟨C (1 / 2) * (N 0 0 + N 1 1), -(C Complex.I * C (1 / 2)) * (N 0 0 - N 1 1), C (1 / 2) * (N 0 1 - N 1 0),
    -(C Complex.I * C (1 / 2)) * (N 0 1 + N 1 0)⟩

theorem matH_quatOf (N : Matrix (Fin 2) (Fin 2) ℂ[X]) : matH (C Complex.I) I_poly (quatOf N) = N := by
  have h2 : (C (1 / 2) : ℂ[X]) * 2 = 1 := by
    rw [show (2 : ℂ[X]) = C 2 by rw [← C_ofNat], ← C_mul, ← C_1]
    norm_num
  have hI := I_poly
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b
  · change C (1 / 2) * (N 0 0 + N 1 1) + C Complex.I * (-(C Complex.I * C (1 / 2)) * (N 0 0 - N 1 1)) = N 0 0
    linear_combination (-(C (1 / 2)) * (N 0 0 - N 1 1)) * hI + N 0 0 * h2
  · change C (1 / 2) * (N 0 1 - N 1 0) + C Complex.I * (-(C Complex.I * C (1 / 2)) * (N 0 1 + N 1 0)) = N 0 1
    linear_combination (-(C (1 / 2)) * (N 0 1 + N 1 0)) * hI + N 0 1 * h2
  · change -(C (1 / 2) * (N 0 1 - N 1 0)) + C Complex.I * (-(C Complex.I * C (1 / 2)) * (N 0 1 + N 1 0)) = N 1 0
    linear_combination (-(C (1 / 2)) * (N 0 1 + N 1 0)) * hI + N 1 0 * h2
  · change C (1 / 2) * (N 0 0 + N 1 1) - C Complex.I * (-(C Complex.I * C (1 / 2)) * (N 0 0 - N 1 1)) = N 1 1
    linear_combination (C (1 / 2) * (N 0 0 - N 1 1)) * hI + N 1 1 * h2

variable {A : Type*}

/-- The matrix of a letter with roots `u` and `v` and with determinant `t`. -/
noncomputable def hyp (u v : ℂ) (t : ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] := !![C v, -1; C (u * v) + t, -C u]

/-- The matrices of the letters and their inverses. -/
noncomputable def hypT (ρ : A × Bool → ℂ) (t : ℂ[X]) (s : A × Bool) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  if s.2 then hyp (ρ (s.1, false)) (ρ (s.1, true)) t else (hyp (ρ (s.1, false)) (ρ (s.1, true)) t).adjugate

theorem det_hyp (u v : ℂ) (t : ℂ[X]) : (hyp u v t).det = t := by
  rw [hyp, det_fin_two_of, C_mul]
  ring

theorem rootSystem_hypT {ρ : A × Bool → ℂ} (hρ : Function.Injective ρ) (h0 : ∀ s, ρ s ≠ 0) {e : ℕ} (he : 1 ≤ e) :
    RootSystem (hypT ρ (X ^ e)) ρ 0 e where
  det s := by
    rw [hypT]
    split_ifs
    · exact det_hyp _ _ _
    · rw [det_adjugate, det_hyp]
      simp
  inv s := by
    obtain ⟨a, b⟩ := s
    cases b with
    | false =>
      simp only [hypT, adjugate_fin_two, Bool.not_false, if_true, Bool.false_eq_true, if_false, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, neg_neg]
      exact Matrix.eta_fin_two _
    | true => rfl
  at_zero s := by
    have h1 : eval 0 ((X : ℂ[X]) ^ e) = 0 := by
      rw [eval_pow, eval_X, zero_pow (by omega)]
    obtain ⟨a, b⟩ := s
    cases b with
    | false =>
      refine ⟨-1, by norm_num, Matrix.ext fun i j => ?_⟩
      change eval 0 ((hyp (ρ (a, false)) (ρ (a, true)) (X ^ e)).adjugate i j) = _
      rw [hyp, adjugate_fin_two_of]
      fin_cases i <;> fin_cases j <;> simp [colV, rowV, h1]
      ring
    | true =>
      refine ⟨1, one_ne_zero, Matrix.ext fun i j => ?_⟩
      change eval 0 (hyp (ρ (a, false)) (ρ (a, true)) (X ^ e) i j) = _
      rw [hyp]
      fin_cases i <;> fin_cases j <;> simp [colV, rowV, h1]
  inj := hρ
  ne := h0

/-- The matrix of a word. -/
theorem matH_word {T : A × Bool → Matrix (Fin 2) (Fin 2) ℂ[X]} (hT : ∀ s, T (s.1, !s.2) = (T s).adjugate) (L : List (A × Bool)) :
    matH (C Complex.I) I_poly (L.map (letG fun a => quatOf (T (a, true)))).prod = (L.map T).prod := by
  rw [_root_.map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  obtain ⟨a, b⟩ := s
  cases b with
  | true => exact matH_quatOf _
  | false =>
    change matH (C Complex.I) I_poly (star (quatOf (T (a, true)))) = T (a, false)
    rw [matH_star, matH_quatOf, ← hT (a, true)]
    rfl

variable [Fintype A]

/-- **The polynomial of four different words is not zero.** -/
theorem quadPoly_ne_zero {W : Fin 4 → List (A × Bool)} (hW : ∀ i, FreeGroup.IsReduced (W i)) (hinj : Function.Injective W) :
    quadPoly W ≠ 0 := by
  let e := Fintype.equivFin (A × Bool)
  let ρ : A × Bool → ℂ := fun s => ((e s : ℕ) : ℂ) + 1
  have hpos : ∀ s, ρ s ≠ 0 := fun s => Nat.cast_add_one_ne_zero _
  have hnat : ∀ {a b : ℕ}, (a : ℂ) + 1 = (b : ℂ) + 1 → a = b := fun h => by exact_mod_cast add_right_cancel h
  have hρ : Function.Injective ρ := fun s s' h => e.injective (Fin.ext (hnat h))
  have hρ2 : Function.Injective fun s => ρ s ^ 2 := fun s s' h => by
    have h1 : ((e s : ℕ) + 1) ^ 2 = ((e s' : ℕ) + 1) ^ 2 := by
      have h2 : (((e s : ℕ) : ℂ) + 1) ^ 2 = (((e s' : ℕ) : ℂ) + 1) ^ 2 := h
      exact_mod_cast h2
    have h2 := Nat.pow_left_injective (n := 2) (by norm_num) h1
    exact e.injective (Fin.ext (by simpa using h2))
  have H := rootSystem_hypT hρ hpos (e := 1) le_rfl
  have H' := rootSystem_hypT hρ2 (fun s => pow_ne_zero 2 (hpos s)) (e := 2) (by norm_num)
  have hind := independent_words H H' _ W le_rfl hW hinj
  -- the quaternions of the matrices
  let Q : A → ℍ[ℂ[X]] := fun a => quatOf (hypT ρ (X ^ 1) (a, true))
  let P : A → ℍ[ℂ[X]] := fun a => quatOf (hypT (fun s => ρ s ^ 2) (X ^ 2) (a, true))
  let E : ℍ[ℂ[X]] := quatOf (vecMulVec (colV (C 0)) (rowV (C 0)))
  let co : ℍ[ℂ[X]] → Fin 4 → ℂ[X] := fun q => ![q.re, q.imI, q.imJ, q.imK]
  let x : Idx A → ℂ[X] := Sum.elim (fun s => co (if s.2.1 then Q s.1 else P s.1) s.2.2) (co E)
  have hx1 : cQ x true = Q := funext fun a => by ext1 <;> simp [cQ, x, co]
  have hx2 : cQ x false = P := funext fun a => by ext1 <;> simp [cQ, x, co]
  have hx3 : cE x = E := by ext1 <;> simp [cE, x, co]
  have hmat : ∀ L, matH (C Complex.I) I_poly (wv Q P E L) =
      wmat (hypT ρ (X ^ 1)) (hypT (fun s => ρ s ^ 2) (X ^ 2)) (vecMulVec (colV (C 0)) (rowV (C 0))) L := fun L => by
    rw [wv, wmat, _root_.map_mul, _root_.map_mul, matH_star, matH_word H.inv, matH_word H'.inv, matH_quatOf]
  intro h0
  have h1 := eval_quadPoly x W
  rw [h0, _root_.map_zero, hx1, hx2, hx3] at h1
  obtain ⟨c, hc, h2⟩ := exists_vecMul_eq_zero_iff.2 h1.symm
  refine hc (hind c ?_)
  have h3 : ∑ i, c i • wv Q P E (W i) = 0 := by
    have h4 : ∀ j, ∑ i, c i * co (wv Q P E (W i)) j = 0 := fun j => congrFun h2 j
    have hsum : ∀ (φ : ℍ[ℂ[X]] →+ ℂ[X]), (∀ (t : ℂ[X]) q, φ (t • q) = t * φ q) → φ (∑ i, c i • wv Q P E (W i)) =
        ∑ i, c i * φ (wv Q P E (W i)) := fun φ hφ => by
      rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun i _ => hφ _ _
    ext1
    · exact (hsum ⟨⟨QuaternionAlgebra.re, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl).trans (h4 0)
    · exact (hsum ⟨⟨QuaternionAlgebra.imI, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl).trans (h4 1)
    · exact (hsum ⟨⟨QuaternionAlgebra.imJ, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl).trans (h4 2)
    · exact (hsum ⟨⟨QuaternionAlgebra.imK, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl).trans (h4 3)
  have h4 := congrArg (matH (C Complex.I) I_poly) h3
  rw [_root_.map_sum, _root_.map_zero] at h4
  rw [← h4]
  exact Finset.sum_congr rfl fun i _ => by rw [matH_smul, hmat]

/-- Close to every point there are coordinates for which finitely many determinants do not vanish. -/
theorem exists_quadDet_ne {𝒲 : Set (Fin 4 → List (A × Bool))} (hf : 𝒲.Finite)
    (h𝒲 : ∀ W ∈ 𝒲, (∀ i, FreeGroup.IsReduced (W i)) ∧ Function.Injective W) (x₀ : Idx A → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Idx A → ℝ, (∀ i, |x i - x₀ i| < ε) ∧ ∀ W ∈ 𝒲, quadDet (cQ x true) (cQ x false) (cE x) W ≠ 0 := by
  let Pr : MvPolynomial (Idx A) ℝ := ∏ W ∈ hf.toFinset, MvPolynomial.map (Int.castRingHom ℝ) (quadPoly W)
  have h0 : Pr ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun W hW h1 => ?_
    obtain ⟨h2, h3⟩ := h𝒲 W (hf.mem_toFinset.1 hW)
    exact quadPoly_ne_zero h2 h3 (MvPolynomial.map_injective _ (RingHom.injective_int _) (h1.trans (_root_.map_zero _).symm))
  by_contra hcon
  push Not at hcon
  refine h0 (MvPolynomial.funext_set (fun i => Set.Ioo (x₀ i - ε) (x₀ i + ε)) (fun i => Set.Ioo_infinite (by linarith)) fun x hx => ?_)
  obtain ⟨W, hW, h1⟩ := hcon x fun i => by
    have h2 := hx i (Set.mem_univ i)
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2]
  rw [_root_.map_zero, _root_.map_prod]
  refine Finset.prod_eq_zero (hf.mem_toFinset.2 hW) ?_
  rw [MvPolynomial.eval_map, ← h1, ← eval_quadPoly]
  rfl

end Explicit

end Paper4
