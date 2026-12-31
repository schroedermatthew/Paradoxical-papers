import Paper4.FirstLetter

/-!
# Paper 4: four words give four independent vectors (Lemma 11)

Over the polynomials in one variable `X` we give the letters explicit matrices on both sides. On the left the determinant is `X`, on
the right it is `X ^ 2`, and all matrices have rank one at `X = 0`. The images of a matrix of rank one under four different reduced
words are linearly independent (`independent_words`).
-/

namespace Paper4

open Quaternion Matrix Polynomial
open scoped Classical

section Vectors

variable {R : Type*} [CommRing R] {A : Type*}

theorem dt_mulVec (N : Matrix (Fin 2) (Fin 2) R) (x y : Fin 2 → R) : dt (N *ᵥ x) (N *ᵥ y) = N.det * dt x y := by
  rw [det_fin_two, dt, dt]
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The image of a vector under a word. -/
def wvec (T : A × Bool → Matrix (Fin 2) (Fin 2) R) (x₀ : Fin 2 → R) (W : List (A × Bool)) : Fin 2 → R := (W.map T).prod *ᵥ x₀

theorem wvec_nil (T : A × Bool → Matrix (Fin 2) (Fin 2) R) (x₀ : Fin 2 → R) : wvec T x₀ [] = x₀ := by
  rw [wvec, List.map_nil, List.prod_nil, one_mulVec]

theorem wvec_cons (T : A × Bool → Matrix (Fin 2) (Fin 2) R) (x₀ : Fin 2 → R) (s : A × Bool) (W : List (A × Bool)) :
    wvec T x₀ (s :: W) = T s *ᵥ wvec T x₀ W := by
  rw [wvec, wvec, List.map_cons, List.prod_cons, mulVec_mulVec]

/-- The determinant of four matrices of rank one, written as vectors with four entries. -/
def gd (p r : Fin 4 → Fin 2 → R) : R :=
  (Matrix.of fun i : Fin 4 => ![p i 0 * r i 0, p i 0 * r i 1, p i 1 * r i 0, p i 1 * r i 1]).det

theorem gd_eq (p r : Fin 4 → Fin 2 → R) : gd p r = dt (p 0) (p 2) * dt (p 1) (p 3) * dt (r 0) (r 1) * dt (r 2) (r 3) -
    dt (p 0) (p 1) * dt (p 2) (p 3) * dt (r 0) (r 2) * dt (r 1) (r 3) := by
  rw [gd, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, submatrix, Fin.succAbove, dt]
  ring

end Vectors

section Roots

variable {A : Type*}

/-- Matrices of the letters over the polynomials, with determinant `X ^ e` and with rank one at `X = 0`. -/
structure RootSystem (T : A × Bool → Matrix (Fin 2) (Fin 2) ℂ[X]) (ρ : A × Bool → ℂ) (ρ₀ : ℂ) (e : ℕ) : Prop where
  det : ∀ s, (T s).det = X ^ e
  inv : ∀ s, T (s.1, !s.2) = (T s).adjugate
  at_zero : ∀ s, ∃ ε : ℂ, ε ≠ 0 ∧ (T s).map (eval 0) = ε • vecMulVec (colV (ρ (s.1, !s.2))) (rowV (ρ s))
  inj : Function.Injective ρ
  ne : ∀ s, ρ s ≠ ρ₀

/-- The line of the image of a word at `X = 0`. -/
def slope (ρ : A × Bool → ℂ) (ρ₀ : ℂ) : List (A × Bool) → ℂ
  | [] => ρ₀
  | s :: _ => ρ (s.1, !s.2)

theorem slope_cons (ρ : A × Bool → ℂ) (ρ₀ : ℂ) (s : A × Bool) (W : List (A × Bool)) : slope ρ ρ₀ (s :: W) = ρ (s.1, !s.2) := rfl

variable {T T' : A × Bool → Matrix (Fin 2) (Fin 2) ℂ[X]} {ρ ρ' : A × Bool → ℂ} {ρ₀ ρ₀' : ℂ} {e : ℕ}

theorem not_eq_flip {s t : A × Bool} (h : (s.1, !s.2) = (t.1, !t.2)) : s = t := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (Bool.not_inj h2)

/-- The length of the longest common beginning of two words. -/
noncomputable def commonLength : List (A × Bool) → List (A × Bool) → ℕ
  | s :: W, t :: W' => if s = t then commonLength W W' + 1 else 0
  | _, _ => 0

/-- `commonLength W W'` is the length of a common beginning, and no common beginning is longer. -/
theorem commonLength_spec : ∀ W W' : List (A × Bool), (∃ P, P <+: W ∧ P <+: W' ∧ P.length = commonLength W W') ∧
    ∀ P, P <+: W → P <+: W' → P.length ≤ commonLength W W'
  | [], W' => ⟨⟨[], List.nil_prefix, List.nil_prefix, by simp [commonLength]⟩, fun P h _ => by simp [List.prefix_nil.1 h]⟩
  | s :: W, [] => ⟨⟨[], List.nil_prefix, List.nil_prefix, by simp [commonLength]⟩, fun P _ h => by simp [List.prefix_nil.1 h]⟩
  | s :: W, t :: W' => by
    obtain ⟨⟨P, h1, h2, h3⟩, h4⟩ := commonLength_spec W W'
    by_cases h : s = t
    · subst h
      refine ⟨⟨s :: P, List.cons_prefix_cons.2 ⟨rfl, h1⟩, List.cons_prefix_cons.2 ⟨rfl, h2⟩, by simp [commonLength, h3]⟩, fun P' h5 h6 => ?_⟩
      rcases P' with - | ⟨u, P'⟩
      · simp
      · obtain ⟨-, h7⟩ := List.cons_prefix_cons.1 h5
        obtain ⟨-, h8⟩ := List.cons_prefix_cons.1 h6
        have h9 := h4 P' h7 h8
        simp [commonLength, h9]
    · refine ⟨⟨[], List.nil_prefix, List.nil_prefix, by simp [commonLength, h]⟩, fun P' h5 h6 => ?_⟩
      rcases P' with - | ⟨u, P'⟩
      · simp
      · obtain ⟨h7, -⟩ := List.cons_prefix_cons.1 h5
        obtain ⟨h8, -⟩ := List.cons_prefix_cons.1 h6
        exact absurd (h7.symm.trans h8) h

theorem commonLength_of_ne {W W' : List (A × Bool)} (h : W.head? ≠ W'.head?) : commonLength W W' = 0 := by
  rcases W with - | ⟨s, W⟩ <;> rcases W' with - | ⟨t, W'⟩
  · rfl
  · rfl
  · rfl
  · rw [commonLength, if_neg fun h1 => h (by rw [h1]; rfl)]

theorem one_le_commonLength {W W' : List (A × Bool)} (h : W.head? = W'.head?) (hW : W ≠ W') : 1 ≤ commonLength W W' := by
  rcases W with - | ⟨s, W⟩ <;> rcases W' with - | ⟨t, W'⟩
  · exact absurd rfl hW
  · simp at h
  · simp at h
  · rw [commonLength, if_pos (Option.some.inj h)]
    exact Nat.le_add_left _ _

namespace RootSystem

theorem slope_inj (H : RootSystem T ρ ρ₀ e) {W W' : List (A × Bool)} (h : slope ρ ρ₀ W = slope ρ ρ₀ W') : W.head? = W'.head? := by
  rcases W with - | ⟨s, W⟩ <;> rcases W' with - | ⟨t, W'⟩
  · rfl
  · exact absurd h.symm (H.ne _)
  · exact absurd h (H.ne _)
  · exact congrArg some (not_eq_flip (H.inj h))

/-- The image of a reduced word at `X = 0`. -/
theorem eval_wvec (H : RootSystem T ρ ρ₀ e) : ∀ W : List (A × Bool), FreeGroup.IsReduced W →
    ∃ κ : ℂ, κ ≠ 0 ∧ (fun i => eval 0 (wvec T (colV (C ρ₀)) W i)) = κ • colV (slope ρ ρ₀ W) := by
  intro W
  induction W with
  | nil =>
    intro _
    refine ⟨1, one_ne_zero, ?_⟩
    rw [wvec_nil]
    ext i
    fin_cases i <;> simp [colV, slope]
  | cons s W ih =>
    intro h
    obtain ⟨κ, hκ, h1⟩ := ih (List.IsChain.tail h)
    obtain ⟨ε, hε, h2⟩ := H.at_zero s
    have h3 : ρ s - slope ρ ρ₀ W ≠ 0 := by
      rw [sub_ne_zero]
      rcases W with - | ⟨t, W⟩
      · exact H.ne s
      · intro h4
        have h5 : s = (t.1, !t.2) := H.inj h4
        have h6 := (List.isChain_cons_cons.1 h).1 (by rw [h5])
        rw [h5] at h6
        exact Bool.not_ne_self _ h6
    refine ⟨ε * κ * (ρ s - slope ρ ρ₀ W), mul_ne_zero (mul_ne_zero hε hκ) h3, ?_⟩
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    have m := fun a b => congrFun (congrFun h2 a) b
    have m00 := m 0 0
    have m01 := m 0 1
    have m10 := m 1 0
    have m11 := m 1 1
    simp only [Matrix.map_apply, Matrix.smul_apply, vecMulVec_apply, colV, rowV, cons_val_zero, cons_val_one, smul_eq_mul, Pi.smul_apply]
      at e0 e1 m00 m01 m10 m11
    rw [wvec_cons, slope_cons]
    have k0 : eval 0 ((T s *ᵥ wvec T ![1, C ρ₀] W) 0) = ε * κ * (ρ s - slope ρ ρ₀ W) := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, eval_add, eval_mul]
      rw [e0, e1, m00, m01]
      ring
    have k1 : eval 0 ((T s *ᵥ wvec T ![1, C ρ₀] W) 1) = ε * κ * (ρ s - slope ρ ρ₀ W) * ρ (s.1, !s.2) := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, eval_add, eval_mul]
      rw [e0, e1, m10, m11]
      ring
    ext i
    fin_cases i
    · change eval 0 ((T s *ᵥ wvec T ![1, C ρ₀] W) 0) = ε * κ * (ρ s - slope ρ ρ₀ W) * 1
      rw [k0, mul_one]
    · exact k1

theorem eval_dt (H : RootSystem T ρ ρ₀ e) {W W' : List (A × Bool)} (hW : FreeGroup.IsReduced W) (hW' : FreeGroup.IsReduced W')
    (h : W.head? ≠ W'.head?) : eval 0 (dt (wvec T (colV (C ρ₀)) W) (wvec T (colV (C ρ₀)) W')) ≠ 0 := by
  obtain ⟨κ, hκ, h1⟩ := H.eval_wvec W hW
  obtain ⟨κ', hκ', h2⟩ := H.eval_wvec W' hW'
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  have f0 := congrFun h2 0
  have f1 := congrFun h2 1
  simp only [colV, cons_val_zero, cons_val_one, smul_eq_mul, Pi.smul_apply] at e0 e1 f0 f1
  have h3 : slope ρ ρ₀ W' - slope ρ ρ₀ W ≠ 0 := sub_ne_zero.2 fun h4 => h (H.slope_inj h4).symm
  rw [dt]
  simp only [eval_sub, eval_mul]
  simp only [colV] at e0 e1 f0 f1 ⊢
  rw [e0, e1, f0, f1, show κ * 1 * (κ' * slope ρ ρ₀ W') - κ * slope ρ ρ₀ W * (κ' * 1) =
    κ * κ' * (slope ρ ρ₀ W' - slope ρ ρ₀ W) by ring]
  exact mul_ne_zero (mul_ne_zero hκ hκ') h3

/-- **Statement (50).** Let `c` be the length of the longest common beginning of two different words. The determinants of the images on
both sides are `X ^ c` and `X ^ (2 * c)`, up to factors that do not vanish at `X = 0`. -/
theorem pairs (H : RootSystem T ρ ρ₀ 1) (H' : RootSystem T' ρ' ρ₀' 2) : ∀ W W' : List (A × Bool), FreeGroup.IsReduced W →
    FreeGroup.IsReduced W' → W ≠ W' → ∃ g h : ℂ[X],
      dt (wvec T (colV (C ρ₀)) W) (wvec T (colV (C ρ₀)) W') = X ^ commonLength W W' * g ∧
      dt (wvec T' (colV (C ρ₀')) W) (wvec T' (colV (C ρ₀')) W') = X ^ (2 * commonLength W W') * h ∧ eval 0 g ≠ 0 ∧ eval 0 h ≠ 0 := by
  have hdiff : ∀ W W' : List (A × Bool), FreeGroup.IsReduced W → FreeGroup.IsReduced W' → W.head? ≠ W'.head? →
      ∃ g h : ℂ[X], dt (wvec T (colV (C ρ₀)) W) (wvec T (colV (C ρ₀)) W') = X ^ commonLength W W' * g ∧
        dt (wvec T' (colV (C ρ₀')) W) (wvec T' (colV (C ρ₀')) W') = X ^ (2 * commonLength W W') * h ∧ eval 0 g ≠ 0 ∧ eval 0 h ≠ 0 :=
    fun W W' hW hW' h => ⟨_, _, by rw [commonLength_of_ne h, pow_zero, one_mul], by rw [commonLength_of_ne h, mul_zero, pow_zero, one_mul],
      H.eval_dt hW hW' h, H'.eval_dt hW hW' h⟩
  intro W
  induction W with
  | nil =>
    intro W' hW hW' hne
    refine hdiff _ _ hW hW' ?_
    rcases W' with - | ⟨t, W'⟩
    · exact absurd rfl hne
    · simp
  | cons s W ih =>
    intro W' hW hW' hne
    by_cases hh : (s :: W).head? = W'.head?
    · rcases W' with - | ⟨t, W'⟩
      · simp at hh
      obtain rfl : s = t := Option.some.inj hh
      -- a common first letter contributes a factor to both determinants
      obtain ⟨g, h, h1, h2, h3, h4⟩ := ih W' (List.IsChain.tail hW) (List.IsChain.tail hW') fun h => hne (by rw [h])
      refine ⟨g, h, ?_, ?_, h3, h4⟩
      · rw [wvec_cons, wvec_cons, dt_mulVec, H.det, h1, commonLength, if_pos rfl]
        ring
      · rw [wvec_cons, wvec_cons, dt_mulVec, H'.det, h2, commonLength, if_pos rfl]
        ring
    · exact hdiff _ _ hW hW' hh

end RootSystem

end Roots

section Independence

variable {A : Type*} {T T' : A × Bool → Matrix (Fin 2) (Fin 2) ℂ[X]} {ρ : A × Bool → ℂ}

/-- The image of a matrix of rank one under a word on both sides. -/
noncomputable def wmat (T T' : A × Bool → Matrix (Fin 2) (Fin 2) ℂ[X]) (E : Matrix (Fin 2) (Fin 2) ℂ[X]) (W : List (A × Bool)) :
    Matrix (Fin 2) (Fin 2) ℂ[X] := (W.map T).prod * E * ((W.map T').prod).adjugate

theorem bool_of_ne {a b : Bool} (h : ¬(!a) = b) : b = a := by
  cases a <;> cases b <;> simp_all

theorem injective_four {α : Type*} {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm,
    h5.symm, h6.symm])

/-- Four matrices are linearly independent. -/
def Ind (N : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ[X]) : Prop := ∀ c : Fin 4 → ℂ[X], ∑ i, c i • N i = 0 → c = 0

theorem Ind.perm {N : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ[X]} {π : Fin 4 → Fin 4} (hπ : Function.Injective π) (h : Ind (N ∘ π)) : Ind N := by
  intro c hc
  have hb : Function.Bijective π := Finite.injective_iff_bijective.1 hπ
  have h1 := h (c ∘ π) (by
    rw [← hc]
    exact Fintype.sum_bijective π hb _ _ fun i => rfl)
  ext1 i
  obtain ⟨j, rfl⟩ := hb.2 i
  exact congrFun h1 j

theorem wmat_eq (W : List (A × Bool)) (a b : ℂ[X]) : wmat T T' (vecMulVec (colV a) (rowV b)) W =
    vecMulVec (wvec T (colV a) W) ![wvec T' (colV b) W 1, -wvec T' (colV b) W 0] := by
  rw [wmat, wvec, wvec, adjugate_fin_two]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, mulVec, dotProduct, colV, rowV] <;> ring

theorem dt_turn (x y : Fin 2 → ℂ[X]) : dt ![x 1, -x 0] ![y 1, -y 0] = dt x y := by
  simp only [dt, cons_val_zero, cons_val_one]
  ring

theorem ind_of_gd {p r : Fin 4 → Fin 2 → ℂ[X]} (h : gd p r ≠ 0) : Ind fun i => vecMulVec (p i) (r i) := by
  intro c hc
  refine eq_zero_of_vecMul_eq_zero h ?_
  have e : ∀ a b, ∑ i, c i * (p i a * r i b) = 0 := fun a b => by
    have h1 := congrFun (congrFun hc a) b
    rw [Matrix.sum_apply] at h1
    simpa [vecMulVec_apply] using h1
  ext1 j
  simp only [vecMul, dotProduct, of_apply]
  fin_cases j
  · simpa using e 0 0
  · simpa using e 0 1
  · simpa using e 1 0
  · simpa using e 1 1

variable (H : RootSystem T ρ 0 1) (H' : RootSystem T' (fun s => ρ s ^ 2) 0 2)
include H H'

/-- The matrix at the start has rank one. -/
theorem gd_words (W : Fin 4 → List (A × Bool)) (hW : ∀ i, FreeGroup.IsReduced (W i)) (hinj : Function.Injective W)
    (h02 : (W 0).head? ≠ (W 2).head?) (h13 : (W 1).head? ≠ (W 3).head?)
    (hor : (W 2).head? = (W 3).head? ∨ Function.Injective fun i => (W i).head?) :
    gd (fun i => wvec T (colV (C 0)) (W i)) (fun i => ![wvec T' (colV (C 0)) (W i) 1, -wvec T' (colV (C 0)) (W i) 0]) ≠ 0 := by
  rw [gd_eq]
  simp only [dt_turn]
  have hne : ∀ i j, i ≠ j → W i ≠ W j := fun i j h h1 => h (hinj h1)
  obtain ⟨g01, k01, a1, b1, u1, v1⟩ := H.pairs H' (W 0) (W 1) (hW _) (hW _) (hne _ _ (by decide))
  obtain ⟨g23, k23, a2, b2, u2, v2⟩ := H.pairs H' (W 2) (W 3) (hW _) (hW _) (hne _ _ (by decide))
  have u3 := H.eval_dt (hW 0) (hW 2) h02
  have u4 := H.eval_dt (hW 1) (hW 3) h13
  have v3 := H'.eval_dt (hW 0) (hW 2) h02
  have v4 := H'.eval_dt (hW 1) (hW 3) h13
  rcases hor with h | h
  · -- the last two words have the same first letter
    rw [a1, a2, b1, b2]
    have h1 := one_le_commonLength h (hne 2 3 (by decide))
    generalize commonLength (W 0) (W 1) = c01
    generalize commonLength (W 2) (W 3) = c23 at h1 ⊢
    intro h3
    have h4 : (X : ℂ[X]) ^ (c01 + c23) * (X * (X ^ (c01 + c23 - 1) * (dt (wvec T (colV (C 0)) (W 0)) (wvec T (colV (C 0)) (W 2)) *
        dt (wvec T (colV (C 0)) (W 1)) (wvec T (colV (C 0)) (W 3)) * k01 * k23)) - g01 * g23 *
          (dt (wvec T' (colV (C 0)) (W 0)) (wvec T' (colV (C 0)) (W 2)) * dt (wvec T' (colV (C 0)) (W 1)) (wvec T' (colV (C 0)) (W 3)))) =
        0 := by
      rw [← h3]
      obtain ⟨d, hd⟩ : ∃ d, c01 + c23 = d + 1 := ⟨c01 + c23 - 1, by omega⟩
      have h5 : (X : ℂ[X]) ^ (2 * c01) * X ^ (2 * c23) = X ^ (c01 + c23) * (X * X ^ d) := by
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1
        omega
      have h6 : (X : ℂ[X]) ^ c01 * X ^ c23 = X ^ (c01 + c23) := (pow_add _ _ _).symm
      rw [show c01 + c23 - 1 = d by omega]
      linear_combination (-(dt (wvec T (colV (C 0)) (W 0)) (wvec T (colV (C 0)) (W 2)) *
        dt (wvec T (colV (C 0)) (W 1)) (wvec T (colV (C 0)) (W 3)) * k01 * k23)) * h5 + (g01 * g23 *
          (dt (wvec T' (colV (C 0)) (W 0)) (wvec T' (colV (C 0)) (W 2)) * dt (wvec T' (colV (C 0)) (W 1)) (wvec T' (colV (C 0)) (W 3)))) * h6
    have h5 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ X_ne_zero)
    have h6 := congrArg (eval 0) h5
    simp only [eval_sub, eval_mul, eval_X, zero_mul, zero_sub, eval_zero] at h6
    exact mul_ne_zero (mul_ne_zero u1 u2) (mul_ne_zero v3 v4) (neg_eq_zero.1 h6)
  · -- four different first letters
    intro h3
    have h4 := congrArg (eval 0) h3
    choose κ hκ hκ' using fun i => H.eval_wvec (W i) (hW i)
    choose μ hμ hμ' using fun i => H'.eval_wvec (W i) (hW i)
    set u : Fin 4 → ℂ := fun i => slope ρ 0 (W i) with hu
    have hsl : ∀ i, slope (fun s => ρ s ^ 2) 0 (W i) = u i ^ 2 := by
      intro i
      simp only [hu]
      rcases W i with - | ⟨s, L⟩
      · simp [slope]
      · rfl
    have hinj' : ∀ i j, i ≠ j → u i - u j ≠ 0 := fun i j hij => sub_ne_zero.2 fun h5 => hij (h (H.slope_inj h5))
    have e0 : ∀ i, eval 0 (wvec T (colV (C 0)) (W i) 0) = κ i := fun i => by simpa [colV] using congrFun (hκ' i) 0
    have e1 : ∀ i, eval 0 (wvec T (colV (C 0)) (W i) 1) = κ i * u i := fun i => by simpa [colV] using congrFun (hκ' i) 1
    have f0 : ∀ i, eval 0 (wvec T' (colV (C 0)) (W i) 0) = μ i := fun i => by simpa [colV] using congrFun (hμ' i) 0
    have f1 : ∀ i, eval 0 (wvec T' (colV (C 0)) (W i) 1) = μ i * u i ^ 2 := fun i => by
      have h5 := congrFun (hμ' i) 1
      rw [hsl] at h5
      simpa [colV] using h5
    simp only [dt, eval_sub, eval_mul, eval_zero, e0, e1, f0, f1] at h4
    have h5 : (κ 0 * κ 1 * κ 2 * κ 3) * (μ 0 * μ 1 * μ 2 * μ 3) * ((u 0 - u 1) * (u 0 - u 2) * (u 0 - u 3) * (u 1 - u 2) * (u 1 - u 3) *
        (u 2 - u 3)) = 0 := by linear_combination -h4
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hκ 0) (hκ 1)) (hκ 2)) (hκ 3))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hμ 0) (hμ 1)) (hμ 2)) (hμ 3)))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hinj' _ _ (by decide)) (hinj' _ _ (by decide)))
        (hinj' _ _ (by decide))) (hinj' _ _ (by decide))) (hinj' _ _ (by decide))) (hinj' _ _ (by decide))) h5

omit H' in
/-- The start of a word moves to the left side. -/
theorem wmat_cons (E : Matrix (Fin 2) (Fin 2) ℂ[X]) (s : A × Bool) (W : List (A × Bool)) :
    wmat T T' E (s :: W) = T s * wmat T T' E W * (T' s).adjugate := by
  rw [wmat, wmat, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, adjugate_mul_distrib]
  simp only [Matrix.mul_assoc]

theorem wmat_back (E : Matrix (Fin 2) (Fin 2) ℂ[X]) (s : A × Bool) (W : List (A × Bool)) :
    T s * wmat T T' E ((s.1, !s.2) :: W) * (T' s).adjugate = (X : ℂ[X]) ^ 3 • wmat T T' E W := by
  rw [wmat_cons H, H.inv, H'.inv, adjugate_adjugate _ (by simp)]
  have h1 : T s * ((T s).adjugate * wmat T T' E W * (T' s).det ^ (Fintype.card (Fin 2) - 2) • T' s) * (T' s).adjugate =
      (T s * (T s).adjugate) * wmat T T' E W * (T' s * (T' s).adjugate) := by
    simp [Matrix.mul_assoc]
  rw [h1, mul_adjugate, mul_adjugate, H.det, H'.det, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul]
  congr 1
  ring

/-- Independence passes to words with a common first letter removed. -/
theorem ind_shift {E : Matrix (Fin 2) (Fin 2) ℂ[X]} {W W' : Fin 4 → List (A × Bool)} (s : A × Bool)
    (h : ∀ i, W i = s :: W' i ∨ W' i = (s.1, !s.2) :: W i) (hI : Ind fun i => wmat T T' E (W' i)) : Ind fun i => wmat T T' E (W i) := by
  -- the factor of each word
  let e : Fin 4 → ℂ[X] := fun i => if W i = s :: W' i then 1 else X ^ 3
  let e' : Fin 4 → ℂ[X] := fun i => if W i = s :: W' i then X ^ 3 else 1
  have hee : ∀ i, e' i * e i = X ^ 3 := fun i => by
    simp only [e, e']
    split_ifs <;> simp
  have hne : ∀ i, e' i ≠ 0 := fun i h1 => by
    have h2 := hee i
    rw [h1, zero_mul] at h2
    exact pow_ne_zero 3 X_ne_zero h2.symm
  have h1 : ∀ i, e i • wmat T T' E (W i) = T s * wmat T T' E (W' i) * (T' s).adjugate := by
    intro i
    simp only [e]
    split_ifs with h2
    · rw [h2, wmat_cons H, one_smul]
    · rw [(h i).resolve_left h2, wmat_back H H']
  intro c hc
  have h2 : ∑ i, (c i * e' i) • wmat T T' E (W' i) = 0 := by
    have h3 : T s * (∑ i, (c i * e' i) • wmat T T' E (W' i)) * (T' s).adjugate = 0 := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have h4 : ∀ i, T s * ((c i * e' i) • wmat T T' E (W' i)) * (T' s).adjugate = (X : ℂ[X]) ^ 3 • (c i • wmat T T' E (W i)) := by
        intro i
        rw [Matrix.mul_smul, Matrix.smul_mul, ← h1, smul_smul, smul_smul, mul_assoc, hee, mul_comm]
      rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.smul_sum, hc, smul_zero]
    have h4 : (X : ℂ[X]) ^ 3 • ∑ i, (c i * e' i) • wmat T T' E (W' i) = 0 := by
      have h5 : (T s).adjugate * (T s * (∑ i, (c i * e' i) • wmat T T' E (W' i)) * (T' s).adjugate) * T' s = 0 := by
        rw [h3, Matrix.mul_zero, Matrix.zero_mul]
      rw [← h5]
      calc (X : ℂ[X]) ^ 3 • ∑ i, (c i * e' i) • wmat T T' E (W' i) =
          ((T s).adjugate * T s) * (∑ i, (c i * e' i) • wmat T T' E (W' i)) * ((T' s).adjugate * T' s) := by
            rw [adjugate_mul, adjugate_mul, H.det, H'.det, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
              Matrix.mul_one, smul_smul]
            congr 1
            ring
        _ = _ := by simp only [Matrix.mul_assoc]
    exact (smul_eq_zero.1 h4).resolve_left (pow_ne_zero 3 X_ne_zero)
  have h3 := hI _ h2
  ext1 i
  exact (mul_eq_zero.1 (congrFun h3 i)).resolve_right (hne i)

/-- **Lemma 11 for the explicit matrices.** Four different reduced words give linearly independent matrices. -/
theorem independent_words : ∀ (n : ℕ) (W : Fin 4 → List (A × Bool)), ∑ i, (W i).length ≤ n → (∀ i, FreeGroup.IsReduced (W i)) →
    Function.Injective W → Ind fun i => wmat T T' (vecMulVec (colV (C 0)) (rowV (C 0))) (W i) := by
  -- the direct argument, after a permutation of the words
  have direct : ∀ W : Fin 4 → List (A × Bool), (∀ i, FreeGroup.IsReduced (W i)) → Function.Injective W →
      (W 0).head? ≠ (W 2).head? → (W 1).head? ≠ (W 3).head? →
        ((W 2).head? = (W 3).head? ∨ Function.Injective fun i => (W i).head?) →
          Ind fun i => wmat T T' (vecMulVec (colV (C 0)) (rowV (C 0))) (W i) := by
    intro W h1 h2 h3 h4 h5
    simp only [wmat_eq]
    exact ind_of_gd (gd_words H H' W h1 h2 h3 h4 h5)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW hinj
    by_cases hh : Function.Injective fun i => (W i).head?
    · exact direct W hW hinj (fun h => absurd (hh h) (by decide)) (fun h => absurd (hh h) (by decide)) (Or.inr hh)
    obtain ⟨a, b, hab', hne⟩ := Function.not_injective_iff.1 hh
    have hab : (W a).head? = (W b).head? := hab'
    obtain ⟨s, hs⟩ : ∃ s, (W a).head? = some s := by
      rcases h1 : (W a).head? with - | s
      · have h2 : W a = [] := List.head?_eq_none_iff.1 h1
        rw [h1] at hab
        exact absurd (hinj (h2.trans (List.head?_eq_none_iff.1 hab.symm).symm)) hne
      · exact ⟨s, rfl⟩
    set I : Finset (Fin 4) := Finset.univ.filter fun i => (W i).head? = some s with hI
    have hmem : ∀ i, i ∈ I ↔ (W i).head? = some s := fun i => by rw [hI, Finset.mem_filter]; simp
    have hcard : I.card + (Finset.univ.filter fun i => ¬(W i).head? = some s).card = 4 := by
      rw [hI, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have ha : a ∈ I := (hmem a).2 hs
    have hb : b ∈ I := (hmem b).2 (hab ▸ hs)
    by_cases hc : I.card = 2
    · -- exactly two words start with `s`
      have h1 : (Finset.univ.filter fun i => ¬(W i).head? = some s).card = 2 := by omega
      obtain ⟨c, d, hcd, h2⟩ := Finset.card_eq_two.1 h1
      have hc' : (W c).head? ≠ some s := by
        have h3 : c ∈ Finset.univ.filter fun i => ¬(W i).head? = some s := by simp [h2]
        exact (Finset.mem_filter.1 h3).2
      have hd' : (W d).head? ≠ some s := by
        have h3 : d ∈ Finset.univ.filter fun i => ¬(W i).head? = some s := by simp [h2]
        exact (Finset.mem_filter.1 h3).2
      have hsb : (W b).head? = some s := hab ▸ hs
      have hπ : Function.Injective ![c, d, a, b] := injective_four hcd (fun h => hc' (h ▸ hs)) (fun h => hc' (h ▸ hsb))
        (fun h => hd' (h ▸ hs)) (fun h => hd' (h ▸ hsb)) hne
      refine Ind.perm hπ (direct (W ∘ ![c, d, a, b]) (fun i => hW _) (hinj.comp hπ) ?_ ?_ (Or.inl hab))
      · change (W c).head? ≠ (W a).head?
        rw [hs]
        exact hc'
      · change (W d).head? ≠ (W b).head?
        rw [hsb]
        exact hd'
    · -- at least three words start with `s`
      have h1 : 3 ≤ I.card := by
        have h2 : 1 < I.card := Finset.one_lt_card.2 ⟨a, ha, b, hb, hne⟩
        omega
      let W' : Fin 4 → List (A × Bool) := fun i => if i ∈ I then (W i).tail else (s.1, !s.2) :: W i
      have hcons : ∀ i ∈ I, W i = s :: (W i).tail := fun i hi => by
        obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 ((hmem i).1 hi)
        rw [hl]
        rfl
      have h2 : ∀ i, W i = s :: W' i ∨ W' i = (s.1, !s.2) :: W i := fun i => by
        by_cases hi : i ∈ I
        · left
          simp only [W', if_pos hi]
          exact hcons i hi
        · right
          simp only [W', if_neg hi]
      have hred : ∀ i, FreeGroup.IsReduced (W' i) := fun i => by
        by_cases hi : i ∈ I
        · simp only [W', if_pos hi]
          exact List.IsChain.tail (hW i)
        · simp only [W', if_neg hi]
          have h3 := hW i
          rcases h4 : W i with - | ⟨t, L⟩
          · exact List.isChain_singleton _
          · rw [h4] at h3
            refine List.isChain_cons_cons.2 ⟨fun h5 => ?_, h3⟩
            by_contra h6
            refine hi ((hmem i).2 ?_)
            rw [h4]
            have h7 : t = s := Prod.ext h5.symm (bool_of_ne h6)
            rw [h7]
            rfl
      have hinj' : Function.Injective W' := by
        intro i i' h3
        by_cases hi : i ∈ I <;> by_cases hi' : i' ∈ I <;> simp only [W', hi, hi', if_true, if_false] at h3
        · exact hinj (by rw [hcons i hi, hcons i' hi', h3])
        · have h4 := hW i
          rw [hcons i hi, h3] at h4
          exact absurd ((List.isChain_cons_cons.1 h4).1 rfl) (by simp)
        · have h4 := hW i'
          rw [hcons i' hi', ← h3] at h4
          exact absurd ((List.isChain_cons_cons.1 h4).1 rfl) (by simp)
        · exact hinj (List.cons_injective h3)
      -- the total length decreases
      have hlen : ∑ i, (W' i).length + I.card = ∑ i, (W i).length + (4 - I.card) := by
        have h3 : ∀ i, (W' i).length + (if i ∈ I then 1 else 0) = (W i).length + (if i ∈ I then 0 else 1) := fun i => by
          by_cases hi : i ∈ I
          · simp only [W', if_pos hi]
            conv_rhs => rw [hcons i hi]
            simp
          · simp only [W', if_neg hi]
            simp
        have h4 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 4)) = Finset.univ) fun i _ => h3 i
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
        have h5 : ∑ i : Fin 4, (if i ∈ I then 1 else 0) = I.card := by simp
        have h6 : ∑ i : Fin 4, (if i ∈ I then 0 else 1) = 4 - I.card := by
          have h7 : ∑ i : Fin 4, ((if i ∈ I then 1 else 0) + (if i ∈ I then 0 else 1)) = 4 := by
            rw [Finset.sum_congr rfl fun i _ => (by split_ifs <;> rfl : (if i ∈ I then 1 else 0) + (if i ∈ I then 0 else 1) = 1)]
            simp
          rw [Finset.sum_add_distrib, h5] at h7
          omega
        rw [h5, h6] at h4
        exact h4
      exact ind_shift H H' s h2 (ih (n - 2) (by
        have h3 : 1 ≤ (W a).length := by rw [hcons a ha]; simp
        have h4 : (W a).length ≤ ∑ i, (W i).length := Finset.single_le_sum (f := fun i => (W i).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
        omega) W' (by omega) hred hinj')

end Independence

end Paper4
