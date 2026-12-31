import Paper4.SystemChoice
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Paper 4: the orbit of the center in dimension four

In a hyperbolic system a short reduced word that contains a letter with a translation moves the center, and the image determines the
first letter of the word (`HyperSystem.first_letter`). This replaces assertion (ii) of Lemma 10.
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Columns

/-- The column `(1, ρ)`. -/
def colV {k : Type*} [CommRing k] (ρ : k) : Fin 2 → k := ![1, ρ]

variable {k : Type*} [Field k]

theorem colV_ne_zero (ρ : k) : colV ρ ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1 : k) = 0)

theorem rankOne_eq (u v : k) : rankOne u v = vecMulVec (colV u) (rowV v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankOne, vecMulVec, colV, rowV]

theorem mul_vecMulVec' (N : Matrix (Fin 2) (Fin 2) k) (l e : Fin 2 → k) : N * vecMulVec l e = vecMulVec (N *ᵥ l) e := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem vecMulVec_mul' (N : Matrix (Fin 2) (Fin 2) k) (l e : Fin 2 → k) : vecMulVec l e * N = vecMulVec l (e ᵥ* N) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem vecMulVec_mul_vecMulVec' (a b l e : Fin 2 → k) : vecMulVec a b * vecMulVec l e = vecMulVec a ((b ⬝ᵥ l) • e) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

theorem vecMulVec_ne_zero {l e : Fin 2 → k} (hl : l ≠ 0) (he : e ≠ 0) : vecMulVec l e ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
  obtain ⟨j, hj⟩ := Function.ne_iff.1 he
  intro h
  exact mul_ne_zero hi hj (congrFun (congrFun h i) j)

theorem row_dot (N : Matrix (Fin 2) (Fin 2) k) (ρ ρ' : k) : rowV ρ' ⬝ᵥ (N *ᵥ colV ρ) = -dt (rowV ρ' ᵥ* N) (rowV ρ) := by
  rw [dt, vecMul_two]
  simp [mulVec, dotProduct, Fin.sum_univ_two, rowV, colV]
  ring

end Columns

variable {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O} (hi : i₀ * i₀ = -1)

/-- The point `z` is not integral, and the columns of its normalized reduction lie on the line of `l`. -/
def Dir (z : 𝔽) (l : Fin 2 → IsLocalRing.ResidueField O) : Prop :=
  ∃ (m : ℝ) (e : Fin 2 → IsLocalRing.ResidueField O), O.valuation m < 1 ∧ e ≠ 0 ∧ l ≠ 0 ∧ Red hi (m • emb4 z) (vecMulVec l e)

variable {hi} {γ : 𝔽 → 𝔽} {ρ ρ' : IsLocalRing.ResidueField O} {w l l' : Fin 2 → IsLocalRing.ResidueField O} {z : 𝔽}

theorem Dir.ne_zero (h : Dir hi z l) : z ≠ 0 := by
  rintro rfl
  obtain ⟨m, e, -, he, hl, h1⟩ := h
  rw [emb4_zero, smul_zero] at h1
  exact vecMulVec_ne_zero hl he (h1.unique Red.zero)

theorem Dir.parallel (h : Dir hi z l) (h' : Dir hi z l') : dt l l' = 0 := by
  obtain ⟨m, e, -, he, hl, h1⟩ := h
  obtain ⟨m', e', -, he', hl', h1'⟩ := h'
  obtain ⟨t, -, h2⟩ := red_parallel h1 h1' (vecMulVec_ne_zero hl he) (vecMulVec_ne_zero hl' he')
  obtain ⟨j, hj⟩ := Function.ne_iff.1 he'
  have h3 : ∀ i, l' i * e' j = t * (l i * e j) := fun i => by simpa [vecMulVec_apply] using congrFun (congrFun h2 i) j
  refine (mul_eq_zero.1 (?_ : dt l l' * e' j = 0)).resolve_right hj
  rw [dt]
  linear_combination l 0 * h3 1 - l 1 * h3 0

/-- A letter with a translation moves the center in its own direction. -/
theorem ExitLetter.dir_zero (h : ExitLetter hi γ ρ' ρ w) (hw : w ≠ 0) : Dir hi (γ 0) (colV ρ') := by
  obtain ⟨ν, A, B, c, c', t, Γ, Γ', hν, h1, ht, hA, hB, hc, hc', hw'⟩ := h
  refine ⟨ν, -(t • w), hν, neg_ne_zero.2 (smul_ne_zero ht hw), colV_ne_zero _, ?_⟩
  have h2 : ν • emb4 (γ 0) = A * (0 - c') * B + ν • c := by
    have h3 := h1 0
    rw [emb4_zero, smul_sub] at h3
    rw [← h3, sub_add_cancel]
  have h3 := ((hA.mul (Red.zero.sub hc')).mul hB).add (hc.smul_small hν)
  rw [← h2, mul_one, add_zero, zero_sub, smul_mul_assoc, Matrix.mul_neg, rankOne_eq, vecMulVec_mul', hw'] at h3
  convert h3 using 1
  ext i j
  simp [vecMulVec_apply]
  ring

/-- A letter with a translation maps other directions to its own direction. -/
theorem ExitLetter.dir (h : ExitLetter hi γ ρ' ρ w) (hz : Dir hi z l) (hl : rowV ρ ⬝ᵥ l ≠ 0) : Dir hi (γ z) (colV ρ') := by
  obtain ⟨ν, A, B, c, c', t, Γ, Γ', hν, h1, ht, hA, hB, hc, hc', hw'⟩ := h
  obtain ⟨m, e, hm, he, -, h2⟩ := hz
  have hmν : O.valuation (m * ν) < 1 := by
    rw [_root_.map_mul]
    exact (mul_le_of_le_one_left' hm.le).trans_lt hν
  refine ⟨m * ν, t • ((rowV ρ ⬝ᵥ l) • e), hmν, smul_ne_zero ht (smul_ne_zero hl he), colV_ne_zero _, ?_⟩
  have h3 : (m * ν) • emb4 (γ z) = A * (m • emb4 z - m • c') * B + (m * ν) • c := by
    have h4 : m • (ν • (emb4 (γ z) - c)) = m • (A * (emb4 z - c') * B) := by rw [h1 z]
    rw [smul_smul, smul_sub] at h4
    rw [← smul_sub, mul_smul_comm, smul_mul_assoc, ← h4, sub_add_cancel]
  have h4 := ((hA.mul (h2.sub (hc'.smul_small hm))).mul hB).add (hc.smul_small hmν)
  rw [← h3, mul_one, add_zero, sub_zero, smul_mul_assoc, rankOne_eq, vecMulVec_mul_vecMulVec'] at h4
  convert h4 using 1
  ext i j
  simp [vecMulVec_apply]
  ring

/-- The motions of all letters. -/
noncomputable def allPerm {C B : Type*} (q r : C → unitQ) (γ : B → 𝔽 ≃ 𝔽) : C ⊕ B → Equiv.Perm 𝔽 := Sum.elim (centralPerm q r) γ

namespace HyperSystem

variable {C B : Type*} {q r : C → unitQ} {γ : B → 𝔽 ≃ 𝔽} {M M' : FreeGroup C → Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)}
  {ρ : B × Bool → IsLocalRing.ResidueField O} {w : B × Bool → Fin 2 → IsLocalRing.ResidueField O} {L : ℕ}
  (H : HyperSystem hi q r γ M M' ρ w L)
include H

theorem M_mul (h h' : FreeGroup C) : M (h * h') = M h * M h' := by
  refine (H.left (h * h')).unique ?_
  rw [_root_.map_mul, qval_mul]
  exact (H.left h).mul (H.left h')

theorem M_one : M 1 = 1 := by
  refine (H.left 1).unique ?_
  rw [_root_.map_one, qval_one]
  exact Red.one

theorem M_inv (h : FreeGroup C) : M h⁻¹ = (M h).adjugate := by
  refine (H.left h⁻¹).unique ?_
  rw [_root_.map_inv, qval_inv]
  exact (H.left h).star

theorem dir_word {z : 𝔽} {l : Fin 2 → IsLocalRing.ResidueField O} (hz : Dir hi z l) (h : FreeGroup C) :
    Dir hi (two4Hom (FreeGroup.lift q h, FreeGroup.lift r h) z) (M h *ᵥ l) := by
  obtain ⟨m, e, hm, he, hl, h1⟩ := hz
  refine ⟨m, e ᵥ* (M' h).adjugate, hm, fun h2 => he ?_, fun h2 => hl ?_, ?_⟩
  · have h3 : (e ᵥ* (M' h).adjugate) ᵥ* M' h = 0 := by rw [h2, zero_vecMul]
    rwa [vecMul_vecMul, adjugate_mul, H.det_right, one_smul, vecMul_one] at h3
  · have h3 : (M h).adjugate *ᵥ (M h *ᵥ l) = 0 := by rw [h2, mulVec_zero]
    rwa [mulVec_mulVec, adjugate_mul, H.det_left, one_smul, one_mulVec] at h3
  · have h2 := ((H.left h).mul h1).mul (H.right h).star
    rw [mul_vecMulVec', vecMulVec_mul'] at h2
    convert h2 using 1
    change m • (qval (FreeGroup.lift q h) * emb4 z * star (qval (FreeGroup.lift r h))) = _
    rw [mul_smul_comm, smul_mul_assoc]

/-- Different words and letters give different directions. -/
theorem col_dt_ne {h h' : FreeGroup C} {s s' : B × Bool} (hL : h.norm + h'.norm < L) (hne : (h, s) ≠ (h', s')) :
    dt (M h *ᵥ colV (ρ s)) (M h' *ᵥ colV (ρ s')) ≠ 0 := by
  have h1 : (h'⁻¹ * h).norm < L := by
    refine (FreeGroup.norm_mul_le _ _).trans_lt ?_
    rw [FreeGroup.norm_inv_eq]
    omega
  have h2 := H.rows (h'⁻¹ * h) 1 s' s h1 (by rw [FreeGroup.norm_one]; omega) fun h3 => hne (by
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    rw [inv_mul_eq_one.1 h4, h5])
  rw [H.M_one, vecMul_one, H.M_mul, H.M_inv] at h2
  intro h3
  refine h2 ?_
  have h4 := row_dot ((M h').adjugate * M h) (ρ s) (ρ s')
  have hd := H.det_left h'
  rw [det_fin_two] at hd
  rw [← neg_eq_zero, ← h4, ← mulVec_mulVec, adjugate_fin_two]
  rw [dt] at h3
  simp only [mulVec, dotProduct, Fin.sum_univ_two, rowV, colV, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    at h3 ⊢
  linear_combination h3

omit H in
theorem lift_cons (x : (C ⊕ B) × Bool) (W : List ((C ⊕ B) × Bool)) (y : 𝔽) : FreeGroup.lift (allPerm q r γ) (FreeGroup.mk (x :: W)) y =
    (cond x.2 (allPerm q r γ x.1) (allPerm q r γ x.1)⁻¹) (FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W) y) := by
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]

omit H in
theorem central_cond (c : C) (b : Bool) (y : 𝔽) : (cond b (allPerm q r γ (Sum.inl c)) (allPerm q r γ (Sum.inl c))⁻¹) y =
    two4Hom (FreeGroup.lift q (FreeGroup.mk [(c, b)]), FreeGroup.lift r (FreeGroup.mk [(c, b)])) y := by
  rw [← lift_centralPerm, FreeGroup.lift_mk, List.map_singleton, List.prod_singleton]
  rfl

omit H in
theorem fix_zero : ∀ W : List ((C ⊕ B) × Bool), (∀ x ∈ W, x.1.isRight = false) →
    FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W) 0 = 0 := by
  intro W
  induction W with
  | nil =>
    intro _
    rw [← FreeGroup.one_eq_mk, _root_.map_one]
    rfl
  | cons x W ih =>
    intro h
    obtain ⟨c | b, e⟩ := x
    · rw [lift_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      exact (central_cond c e 0).trans (map_zero _)
    · have h1 := h _ List.mem_cons_self
      simp at h1

/-- **The image of the center under a short word.** -/
theorem dir_list {n : ℕ} (hn : n < L) : ∀ W : List ((C ⊕ B) × Bool), FreeGroup.IsReduced W → W.length ≤ n → (∃ x ∈ W, x.1.isRight = true) →
    ∃ (T : List (C × Bool)) (s : B × Bool) (W₂ : List ((C ⊕ B) × Bool)),
      W = T.map (fun c => (Sum.inl c.1, c.2)) ++ (Sum.inr s.1, s.2) :: W₂ ∧
        Dir hi (FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W) 0) (M (FreeGroup.mk T) *ᵥ colV (ρ (s.1, !s.2))) := by
  intro W
  induction W with
  | nil => simp
  | cons x W ih =>
    intro hred hlen hx
    have hred' : FreeGroup.IsReduced W := List.IsChain.tail hred
    rw [List.length_cons] at hlen
    obtain ⟨c | b, e⟩ := x
    · obtain ⟨T, s, W₂, rfl, h2⟩ := ih hred' (by omega) (by
        obtain ⟨y, hy, hy'⟩ := hx
        rcases List.mem_cons.1 hy with rfl | hy
        · simp at hy'
        · exact ⟨y, hy, hy'⟩)
      refine ⟨(c, e) :: T, s, W₂, rfl, ?_⟩
      rw [lift_cons]
      have h3 := H.dir_word h2 (FreeGroup.mk [(c, e)])
      rw [mulVec_mulVec, ← H.M_mul, FreeGroup.mul_mk] at h3
      rw [show (cond e (allPerm q r γ (Sum.inl c)) (allPerm q r γ (Sum.inl c))⁻¹) _ = _ from central_cond c e _]
      exact h3
    · have hletter : ExitLetter hi (⇑(cond e (allPerm q r γ (Sum.inr b)) (allPerm q r γ (Sum.inr b))⁻¹ : Equiv.Perm 𝔽)) (ρ (b, !e))
          (ρ (b, e)) (w (b, e)) := by
        cases e with
        | true => exact (H.letter b).1
        | false => exact (H.letter b).2
      refine ⟨[], (b, e), W, rfl, ?_⟩
      rw [lift_cons, ← FreeGroup.one_eq_mk, H.M_one, one_mulVec]
      by_cases hW : ∃ x ∈ W, x.1.isRight = true
      · obtain ⟨T, s, W₂, rfl, h2⟩ := ih hred' (by omega) hW
        refine hletter.dir h2 ?_
        rw [row_dot, neg_ne_zero]
        have h3 : (FreeGroup.mk T).norm < L := by
          refine FreeGroup.norm_mk_le.trans_lt ?_
          rw [List.length_append, List.length_map] at hlen
          omega
        have h4 := H.rows (FreeGroup.mk T) 1 (b, e) (s.1, !s.2) h3 (by rw [FreeGroup.norm_one]; omega) fun h5 => by
          obtain ⟨h6, h7⟩ := Prod.mk.inj h5
          have h8 : FreeGroup.IsReduced T := by
            have h9 : List.IsChain _ (T.map fun c : C × Bool => ((Sum.inl c.1 : C ⊕ B), c.2)) := (List.isChain_append.1 hred').1
            rw [List.isChain_map] at h9
            exact h9.imp fun a b h10 h11 => h10 (congrArg Sum.inl h11)
          have h9 : T = [] := by
            have h10 := congrArg FreeGroup.toWord h6
            rwa [FreeGroup.toWord_mk, h8.reduce_eq, FreeGroup.toWord_one] at h10
          subst h9
          obtain ⟨h10, h11⟩ := Prod.mk.inj h7
          have h12 := (List.isChain_cons_cons.1 hred).1 (congrArg Sum.inr h10)
          simp only at h12
          rw [h11] at h12
          exact Bool.not_ne_self _ h12
        rwa [H.M_one, vecMul_one] at h4
      · have h3 : FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W) 0 = 0 := fix_zero W fun x hx => by
          by_contra h4
          exact hW ⟨x, hx, by simpa using h4⟩
        rw [h3]
        exact hletter.dir_zero (H.ne _)

/-- A short reduced word with a translated letter moves the center. -/
theorem center_ne {n : ℕ} (hn : n < L) {W : List ((C ⊕ B) × Bool)} (hW : FreeGroup.IsReduced W) (hl : W.length ≤ n)
    (hB : ∃ x ∈ W, x.1.isRight = true) : FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W) 0 ≠ 0 := by
  obtain ⟨T, s, W₂, -, h⟩ := H.dir_list hn W hW hl hB
  exact h.ne_zero

/-- **The image of the center determines the first letter of the word.** -/
theorem first_letter {n : ℕ} (hn : n + n < L) {W W' : List ((C ⊕ B) × Bool)} (hW : FreeGroup.IsReduced W) (hl : W.length ≤ n)
    (hB : ∃ x ∈ W, x.1.isRight = true) (hW' : FreeGroup.IsReduced W') (hl' : W'.length ≤ n) (hB' : ∃ x ∈ W', x.1.isRight = true)
    (h : FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W) 0 = FreeGroup.lift (allPerm q r γ) (FreeGroup.mk W') 0) : W.head? = W'.head? := by
  obtain ⟨T, s, W₂, rfl, h1⟩ := H.dir_list (by omega) W hW hl hB
  obtain ⟨T', s', W₂', rfl, h2⟩ := H.dir_list (by omega) W' hW' hl' hB'
  rw [← h] at h2
  have h3 := h1.parallel h2
  have hred : ∀ {T : List (C × Bool)} {x} {W₂ : List ((C ⊕ B) × Bool)}, FreeGroup.IsReduced (T.map (fun c => (Sum.inl c.1, c.2)) ++ x :: W₂) →
      FreeGroup.IsReduced T := fun {T x W₂} h4 => by
    have h9 : List.IsChain _ (T.map fun c : C × Bool => ((Sum.inl c.1 : C ⊕ B), c.2)) := (List.isChain_append.1 h4).1
    rw [List.isChain_map] at h9
    exact h9.imp fun a b h10 h11 => h10 (congrArg Sum.inl h11)
  by_contra hne
  have hnorm : ∀ {T : List (C × Bool)}, (FreeGroup.mk T).norm ≤ T.length := FreeGroup.norm_mk_le
  refine H.col_dt_ne (h := FreeGroup.mk T) (h' := FreeGroup.mk T') (s := (s.1, !s.2)) (s' := (s'.1, !s'.2)) ?_ (fun h4 => hne ?_) h3
  · have h4 := hnorm (T := T)
    have h5 := hnorm (T := T')
    rw [List.length_append, List.length_map] at hl hl'
    omega
  · obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    have h7 := congrArg FreeGroup.toWord h5
    rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hred hW).reduce_eq, (hred hW').reduce_eq] at h7
    obtain ⟨h8, h9⟩ := Prod.mk.inj h6
    have h10 : s = s' := Prod.ext h8 (Bool.not_inj h9)
    subst h7 h10
    cases T <;> rfl

end HyperSystem

end Paper4
