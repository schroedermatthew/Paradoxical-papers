import Paper4.QuaternionRotations
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Paper 4: the edge count in dimension three (Lemma 13)

We approximate given rotations and translations by rational ones so that every finite graph of the motions has at most `1 + 1 / M`
times as many edges as vertices. For a prime `p` we prescribe the residues of the quaternions and offsets modulo `p`.
-/

namespace Paper4

open Quaternion
open scoped Classical

section Ring

/-- A valuation ring of the real numbers with the prime number `p` in its maximal ideal. -/
theorem exists_valuationSubring (p : ℕ) [hp : Fact p.Prime] : ∃ O : ValuationSubring ℝ, O.valuation (p : ℝ) < 1 := by
  let P : (Int.castRingHom ℝ).range := ⟨(p : ℝ), (p : ℤ), by simp⟩
  have hI : Ideal.span {P} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨⟨y, n, hn⟩, hy⟩ := h.exists_right_inv
    have h1 : (p : ℝ) * n = 1 := by
      have h2 := congrArg Subtype.val hy
      change (p : ℝ) * y = 1 at h2
      rw [← hn] at h2
      simpa using h2
    have h2 : (p : ℤ) * n = 1 := by exact_mod_cast h1
    have h3 : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨n, by rw [h2]; rfl⟩
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h3))
  obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {P}) hI
  have h1 : (p : ℝ) ∈ V.nonunits := hV ⟨P, Ideal.subset_span rfl, rfl⟩
  exact ⟨V, V.mem_nonunits_iff.1 h1⟩

variable {O : ValuationSubring ℝ} {p : ℕ} [Fact p.Prime]

theorem charP_residueField (hO : O.valuation (p : ℝ) < 1) : CharP (IsLocalRing.ResidueField O) p := by
  have h1 : ((p : O) : ℝ) = p := by simp
  have h2 : ((p : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h1]
    exact hO
  have h3 := CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h2
  rw [← h3]
  exact ringChar.charP _

/-- Rational numbers with a prescribed residue are dense. -/
theorem exists_approx (hp2 : p ≠ 2) [CharP (IsLocalRing.ResidueField O) p] (t : ZMod p) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℚ) (z : O), (z : ℝ) = q ∧ |(q : ℝ) - r| < ε ∧
      IsLocalRing.residue O z = ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O) t := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h2 : IsUnit (2 : O) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have h3 : IsLocalRing.residue O (2 : O) = ((2 : ℕ) : IsLocalRing.ResidueField O) := by
      rw [← map_natCast (IsLocalRing.residue O)]
      rfl
    rw [h3, Ne, CharP.cast_eq_zero_iff _ p]
    exact fun h4 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4)
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  have hw' : (w : ℝ) = 1 / 2 := by
    have h3 : (2 : ℝ) * w = 1 := by
      have h4 := congrArg Subtype.val hw
      exact h4
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε / p := exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  set X : ℝ := (r - t.val) * 2 ^ k / p with hX
  set n : ℤ := ⌊X⌋ with hn
  refine ⟨t.val + p * (n * (1 / 2) ^ k), (t.val : O) + (p : O) * ((n : O) * w ^ k), ?_, ?_, ?_⟩
  · push_cast
    rw [hw']
  · have h3 : ((t.val + p * (n * (1 / 2) ^ k) : ℚ) : ℝ) - r = -((X - n) * (p * (1 / 2) ^ k)) := by
      push_cast
      rw [hX]
      have h4 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
      field_simp
      have h5 : ((1 : ℝ) / 2) ^ k = (2 ^ k)⁻¹ := by rw [one_div, inv_pow]
      ring_nf at h4 ⊢
      linear_combination (r - t.val) * h4
    have h4 : 0 ≤ X - n := sub_nonneg.2 (Int.floor_le X)
    have h5 : X - n < 1 := by linarith [Int.lt_floor_add_one X]
    have h6 : (0 : ℝ) < p * (1 / 2) ^ k := by positivity
    have h7 : (p : ℝ) * (1 / 2) ^ k < ε := by
      have := (lt_div_iff₀ hp0).1 hk
      linarith
    rw [h3, abs_neg, abs_of_nonneg (mul_nonneg h4 h6.le)]
    nlinarith
  · have h3 : IsLocalRing.residue O (p : O) = 0 := by
      rw [map_natCast]
      exact CharP.cast_eq_zero _ p
    rw [_root_.map_add, _root_.map_mul, h3, zero_mul, add_zero, map_natCast, ZMod.natCast_val, ZMod.castHom_apply]

end Ring

section Residues

variable {O : ValuationSubring ℝ} {k₀ : Type*} [Field k₀] (j : k₀ →+* IsLocalRing.ResidueField O) {i₁ h : k₀}

theorem redH_apply {i₀ : IsLocalRing.ResidueField O} (hi : i₀ * i₀ = -1) (X : ℍ[O]) : redH hi X =
    !![IsLocalRing.residue O X.re + i₀ * IsLocalRing.residue O X.imI, IsLocalRing.residue O X.imJ + i₀ * IsLocalRing.residue O X.imK;
      -IsLocalRing.residue O X.imJ + i₀ * IsLocalRing.residue O X.imK,
      IsLocalRing.residue O X.re - i₀ * IsLocalRing.residue O X.imI] := rfl

/-- The residues of a quaternion that reduces to a matrix of rank one. -/
theorem redH_rankOne (hi₁ : i₁ * i₁ = -1) (hh : h * 2 = 1) (hi : j i₁ * j i₁ = -1) {u v : k₀} {X : ℍ[O]}
    (h0 : IsLocalRing.residue O X.re = j ((v - u) * h)) (h1 : IsLocalRing.residue O X.imI = j (-i₁ * (u + v) * h))
    (h2 : IsLocalRing.residue O X.imJ = j (-(1 + u * v) * h)) (h3 : IsLocalRing.residue O X.imK = j (i₁ * (1 - u * v) * h)) :
    redH hi X = rankOne (j u) (j v) := by
  rw [redH_apply, h0, h1, h2, h3]
  simp only [← _root_.map_mul, ← _root_.map_add, ← _root_.map_sub, ← _root_.map_neg]
  ext a b
  fin_cases a <;> fin_cases b
  · refine congrArg j ?_
    linear_combination (-(u + v) * h) * hi₁ + v * hh
  · refine (congrArg j (?_ : _ = (-1 : k₀))).trans (by rw [_root_.map_neg, _root_.map_one]; rfl)
    linear_combination ((1 - u * v) * h) * hi₁ - hh
  · refine (congrArg j (?_ : _ = u * v)).trans (_root_.map_mul j u v)
    linear_combination ((1 - u * v) * h) * hi₁ + (u * v) * hh
  · refine (congrArg j (?_ : _ = -u)).trans (_root_.map_neg j u)
    linear_combination ((u + v) * h) * hi₁ - u * hh

/-- The residues of an offset: the matrix `K(w)` with the rows `(1/2, 0)` and `(w, -1/2)`. -/
theorem redH_offset (hi₁ : i₁ * i₁ = -1) (hh : h * 2 = 1) (hi : j i₁ * j i₁ = -1) {w : k₀} {X : ℍ[O]}
    (h0 : IsLocalRing.residue O X.re = 0) (h1 : IsLocalRing.residue O X.imI = j (-(i₁ * h)))
    (h2 : IsLocalRing.residue O X.imJ = j (-(w * h))) (h3 : IsLocalRing.residue O X.imK = j (-(i₁ * w * h))) :
    redH hi X = !![j h, 0; j w, -j h] := by
  rw [redH_apply, h0, h1, h2, h3, zero_add, zero_sub]
  simp only [← _root_.map_mul, ← _root_.map_add, ← _root_.map_neg]
  ext a b
  fin_cases a <;> fin_cases b
  · refine congrArg j ?_
    linear_combination (-h) * hi₁
  · refine (congrArg j (?_ : _ = (0 : k₀))).trans (_root_.map_zero j)
    linear_combination (-(w * h)) * hi₁
  · refine congrArg j ?_
    linear_combination (-(w * h)) * hi₁ + w * hh
  · refine congrArg j ?_
    linear_combination h * hi₁

theorem rankOne_mul {k : Type*} [CommRing k] (c₁ w₁ c₂ w₂ : k) :
    rankOne c₁ w₁ * rankOne c₂ w₂ = (w₁ - c₂) • rankOne c₁ w₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankOne, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The offsets `c` and `c'` give `B = c q - q c'` the same reduction as `q`. -/
theorem offset_mul {k : Type*} [CommRing k] {H U V : k} (hH : H * 2 = 1) :
    !![H, 0; U, -H] * rankOne U V - rankOne U V * !![H, 0; V, -H] = rankOne U V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankOne]
  · ring
  · linear_combination -hH
  · linear_combination -(U * V) * hH
  · ring

theorem redH_star {i₀ : IsLocalRing.ResidueField O} (hi : i₀ * i₀ = -1) {X : ℍ[O]} {κ u v : IsLocalRing.ResidueField O}
    (h : redH hi X = κ • rankOne u v) : redH hi (star X) = -(κ • rankOne v u) := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  rw [redH_apply] at e00 e01 e10 e11 ⊢
  simp only [rankOne, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e01 e10 e11
  ext a b
  fin_cases a <;> fin_cases b <;> simp [rankOne]
  · linear_combination e11
  · linear_combination -e01
  · linear_combination -e10
  · linear_combination e00

variable {A : Type*} {i₀ : IsLocalRing.ResidueField O} {hi : i₀ * i₀ = -1} {u v : A → IsLocalRing.ResidueField O} {q : A → ℍ[O]}

/-- The quaternions of the letters and their inverses. -/
noncomputable def letterQ (q : A → ℍ[O]) (s : A × Bool) : ℍ[O] := if s.2 then q s.1 else star (q s.1)

theorem redH_letterQ (hq : ∀ a, redH hi (q a) = rankOne (u a) (v a)) (s : A × Bool) :
    ∃ κ : IsLocalRing.ResidueField O, κ ≠ 0 ∧ redH hi (letterQ q s) = κ • rankOne (rt u v (s.1, !s.2)) (rt u v s) := by
  obtain ⟨a, b⟩ := s
  cases b with
  | true => exact ⟨1, one_ne_zero, by rw [one_smul]; exact hq a⟩
  | false =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    have h1 := redH_star hi (κ := 1) (by rw [one_smul]; exact hq a)
    rw [neg_one_smul]
    rwa [one_smul] at h1

theorem incH_star (X : ℍ[O]) : incH O (star X) = star (incH O X) := by ext <;> simp [incH, mapH]

/-- **The equation of the inverse letter**, with the conjugate quaternion and the offsets exchanged. -/
theorem inverse_equation {x y : EuclideanSpace ℝ (Fin 3)} {Q E F : ℍ[O]} (hE : star E = -E) (hF : star F = -F)
    (h : emb3 y * incH O Q = incH O Q * emb3 x + incH O (E * Q - Q * F)) :
    emb3 x * incH O (star Q) = incH O (star Q) * emb3 y + incH O (F * star Q - star Q * E) := by
  have hs : ∀ z : EuclideanSpace ℝ (Fin 3), star (emb3 z) = -emb3 z := fun z => by ext <;> simp [emb3]
  have h1 := congrArg star h
  rw [star_mul, star_add, star_mul, hs, hs, ← incH_star, ← incH_star, star_sub, star_mul, star_mul, hE, hF, mul_neg, neg_mul, mul_neg,
    neg_mul, _root_.map_sub, _root_.map_neg, _root_.map_neg] at h1
  rw [_root_.map_sub, ← sub_eq_zero]
  rw [← sub_eq_zero] at h1
  rw [← h1]
  abel

end Residues

section Main

theorem norm_lt_of_coords {x : ℍ[ℝ]} {η : ℝ} (h0 : |x.re| < η) (h1 : |x.imI| < η) (h2 : |x.imJ| < η) (h3 : |x.imK| < η) :
    ‖x‖ < 3 * η := by
  have h4 : ‖x‖ * ‖x‖ = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by rw [← normSq_eq_norm_mul_self, normSq_def']
  have h5 : ∀ {y : ℝ}, |y| < η → y ^ 2 < η ^ 2 := fun {y} hy => by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hy (abs_nonneg y) two_ne_zero
  have hη : 0 < η := (abs_nonneg _).trans_lt h0
  have h6 := h5 h0
  have h7 := h5 h1
  have h8 := h5 h2
  have h9 := h5 h3
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

variable {A : Type*} [Fintype A]

/-- **Residue systems.** Beyond every bound there is a prime `p` with a root of `-1`, and a valuation ring of the real numbers with
the residue characteristic `p`. Rational numbers with prescribed residues approximate all real numbers. -/
theorem exists_residue_system (n : ℕ) : ∃ (p : ℕ) (_ : Fact p.Prime) (O : ValuationSubring ℝ)
    (_ : CharP (IsLocalRing.ResidueField O) p) (i₁ h : ZMod p), n < p ∧ p % 4 = 1 ∧ i₁ * i₁ = -1 ∧ h * 2 = 1 ∧ ∀ ε > (0 : ℝ),
      ∃ zz : ZMod p → ℝ → O, (∀ t x, ∃ q : ℚ, (zz t x : ℝ) = q) ∧ (∀ t x, |(zz t x : ℝ) - x| < ε) ∧
        ∀ t x, IsLocalRing.residue O (zz t x) = ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O) t := by
  obtain ⟨p, hp, hpn, hp4⟩ := Nat.exists_prime_gt_modEq_one n (by norm_num : (4 : ℕ) ≠ 0)
  haveI : Fact p.Prime := ⟨hp⟩
  have hp41 : p % 4 = 1 := by simpa [Nat.ModEq] using hp4
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hp41
  obtain ⟨O, hO⟩ := exists_valuationSubring p
  haveI := charP_residueField hO
  obtain ⟨i₁, hi₁⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
  refine ⟨p, inferInstance, O, inferInstance, i₁, 2⁻¹, hpn, hp41, hi₁.symm, inv_mul_cancel₀ h20, fun ε hε => ?_⟩
  choose qq zz hz1 hz2 hz3 using fun (t : ZMod p) (x : ℝ) => exists_approx (O := O) hp2 t x hε
  exact ⟨zz, fun t x => ⟨_, hz1 t x⟩, fun t x => by rw [hz1]; exact hz2 t x, hz3⟩

/-- **Lemma 13 (the edge count in three dimensions)**, with rotations given by quaternions. The rotations and translations can be
approximated by rational ones so that finite graphs of the motions have hardly more edges than vertices, also after a common scaling
of the translations. -/
theorem lemma13_quaternions (Q : A → ℍ[ℝ]) (τ : A → EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ (q : A → ℍ[ℝ]) (σ : A → EuclideanSpace ℝ (Fin 3)), (∀ a, q a ≠ 0 ∧ IsRatQ (q a) ∧ σ a ∈ ratPoints (Fin 3)) ∧
      (∀ a, ‖q a - Q a‖ < ε ∧ ‖σ a - τ a‖ < ε) ∧
      ∀ t : ℝ, t ≠ 0 → ∀ (Y : Finset (EuclideanSpace ℝ (Fin 3))) (K : Finset (EuclideanSpace ℝ (Fin 3) × A)),
        (∀ e ∈ K, e.1 ∈ Y ∧ rotQ (q e.2) e.1 + t • σ e.2 ∈ Y) → M * K.card ≤ (M + 1) * Y.card := by
  obtain ⟨p, _, O, _, i₁, h, hpM, _, hi₁, hh, happ⟩ := exists_residue_system (max (M + 1) (2 * Fintype.card A))
  set j := ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O) with hj
  have hi : j i₁ * j i₁ = -1 := by rw [← _root_.map_mul, hi₁, _root_.map_neg, _root_.map_one]
  have hH : j h * 2 = 1 := by rw [← map_ofNat j 2, ← _root_.map_mul, hh, _root_.map_one]
  have h2 : (2 : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h3
    rw [h3, mul_zero] at hH
    exact zero_ne_one hH
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (A × Bool) ≤ Fintype.card (ZMod p) by
    rw [Fintype.card_prod, Fintype.card_bool, ZMod.card]
    have := (le_max_right (M + 1) (2 * Fintype.card A)).trans hpM.le
    omega)
  obtain ⟨zz, hz1, hz, hz3⟩ := happ (ε / 8) (by positivity)
  choose qq hz1 using hz1
  let q₀ : A → ℍ[O] := fun a => ⟨zz ((r (a, true) - r (a, false)) * h) (Q a).re,
    zz (-i₁ * (r (a, false) + r (a, true)) * h) (Q a).imI, zz (-(1 + r (a, false) * r (a, true)) * h) (Q a).imJ,
    zz (i₁ * (1 - r (a, false) * r (a, true)) * h) (Q a).imK⟩
  let E : A → ℍ[O] := fun a =>
    ⟨0, zz (-(i₁ * h)) (τ a 0), zz (-(r (a, false) * h)) (τ a 1), zz (-(i₁ * r (a, false) * h)) (τ a 2)⟩
  let F : A → ℍ[O] := fun a => ⟨0, zz (-(i₁ * h)) 0, zz (-(r (a, true) * h)) 0, zz (-(i₁ * r (a, true) * h)) 0⟩
  let u : A → IsLocalRing.ResidueField O := fun a => j (r (a, false))
  let v : A → IsLocalRing.ResidueField O := fun a => j (r (a, true))
  have hq₀ : ∀ a, redH hi (q₀ a) = rankOne (u a) (v a) := fun a =>
    redH_rankOne j hi₁ hh hi (hz3 _ _) (hz3 _ _) (hz3 _ _) (hz3 _ _)
  have hE : ∀ a, redH hi (E a) = !![j h, 0; u a, -j h] := fun a =>
    redH_offset j hi₁ hh hi (_root_.map_zero _) (hz3 _ _) (hz3 _ _) (hz3 _ _)
  have hF : ∀ a, redH hi (F a) = !![j h, 0; v a, -j h] := fun a =>
    redH_offset j hi₁ hh hi (_root_.map_zero _) (hz3 _ _) (hz3 _ _) (hz3 _ _)
  let e : A → EuclideanSpace ℝ (Fin 3) := fun a =>
    !₂[(zz (-(i₁ * h)) (τ a 0) : ℝ), (zz (-(r (a, false) * h)) (τ a 1) : ℝ), (zz (-(i₁ * r (a, false) * h)) (τ a 2) : ℝ)]
  let f : A → EuclideanSpace ℝ (Fin 3) := fun a =>
    !₂[(zz (-(i₁ * h)) 0 : ℝ), (zz (-(r (a, true) * h)) 0 : ℝ), (zz (-(i₁ * r (a, true) * h)) 0 : ℝ)]
  have he : ∀ a, emb3 (e a) = incH O (E a) := fun a => by ext <;> simp [emb3, incH, mapH, E, e]
  have hf : ∀ a, emb3 (f a) = incH O (F a) := fun a => by ext <;> simp [emb3, incH, mapH, F, f]
  let q : A → ℍ[ℝ] := fun a => incH O (q₀ a)
  have hq : ∀ a, q a ≠ 0 := fun a h0 => by
    have h3 : q₀ a = 0 := incH_injective (h0.trans (_root_.map_zero _).symm)
    have h4 := hq₀ a
    rw [h3, _root_.map_zero] at h4
    have h5 := congrFun (congrFun h4 0) 1
    simp [rankOne] at h5
  let σ : A → EuclideanSpace ℝ (Fin 3) := fun a => e a - rotQ (q a) (f a)
  have hratq : ∀ a, IsRatQ (q a) := fun a =>
    ⟨⟨qq _ _, qq _ _, qq _ _, qq _ _⟩, by ext <;> exact (hz1 _ _).symm⟩
  have hrate : ∀ a, e a ∈ ratPoints (Fin 3) := fun a i => by
    fin_cases i
    · exact ⟨_, hz1 _ _⟩
    · exact ⟨_, hz1 _ _⟩
    · exact ⟨_, hz1 _ _⟩
  have hratf : ∀ a, f a ∈ ratPoints (Fin 3) := fun a i => by
    fin_cases i
    · exact ⟨_, hz1 _ _⟩
    · exact ⟨_, hz1 _ _⟩
    · exact ⟨_, hz1 _ _⟩
  refine ⟨q, σ, fun a => ⟨hq a, hratq a, ratPoints_sub (hrate a) (rotQ_mem_ratPoints (hq a) (hratq a) (hratf a))⟩,
    fun a => ⟨?_, ?_⟩, ?_⟩
  · have h3 : ‖q a - Q a‖ < 3 * (ε / 8) := norm_lt_of_coords (hz _ _) (hz _ _) (hz _ _) (hz _ _)
    linarith
  · have h0 : |(0 : ℝ)| < ε / 8 := by
      rw [abs_zero]
      positivity
    have h3 : ‖e a - τ a‖ < 3 * (ε / 8) := by
      rw [← norm_emb3]
      exact norm_lt_of_coords h0 (hz _ _) (hz _ _) (hz _ _)
    have h4 : ‖f a‖ < 3 * (ε / 8) := by
      rw [← norm_emb3]
      have h5 : ∀ t, |(zz t 0 : ℝ)| < ε / 8 := fun t => by
        have h6 := hz t 0
        rwa [sub_zero] at h6
      exact norm_lt_of_coords h0 (h5 _) (h5 _) (h5 _)
    calc ‖σ a - τ a‖ = ‖(e a - τ a) - rotQ (q a) (f a)‖ := by
          congr 1
          change e a - rotQ (q a) (f a) - τ a = _
          abel
      _ ≤ ‖e a - τ a‖ + ‖rotQ (q a) (f a)‖ := norm_sub_le _ _
      _ < ε := by
          rw [LinearIsometryEquiv.norm_map]
          linarith
  · -- the edge count
    let g : A → EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3) := fun a =>
      ((rotQ (q a)).toIsometryEquiv.trans (IsometryEquiv.addRight (σ a))).toEquiv
    have hg : ∀ a x, g a x = rotQ (q a) x + σ a := fun _ _ => rfl
    have hsE : ∀ a, star (E a) = -E a := fun a => by ext <;> simp [E]
    have hsF : ∀ a, star (F a) = -F a := fun a => by ext <;> simp [F]
    have heq : ∀ a x, emb3 (g a x) * incH O (q₀ a) = incH O (q₀ a) * emb3 x + incH O (E a * q₀ a - q₀ a * F a) := fun a x => by
      rw [hg, emb3_add, emb3_sub, add_mul, sub_mul, emb3_rotQ (hq a), emb3_rotQ (hq a), he, hf, _root_.map_sub, _root_.map_mul,
        _root_.map_mul]
    have hred : Reduces g hi fun s => j (r s) := by
      rintro ⟨a, b⟩
      cases b with
      | true =>
        refine ⟨q₀ a, E a * q₀ a - q₀ a * F a, heq a, ⟨1, Or.inl rfl, by rw [one_smul]; exact hq₀ a⟩, ?_⟩
        rw [_root_.map_sub, _root_.map_mul, _root_.map_mul, hE, hF, hq₀]
        exact offset_mul hH
      | false =>
        have h3 : redH hi (star (q₀ a)) = -rankOne (v a) (u a) := by
          have h4 := redH_star hi (κ := 1) (by rw [one_smul]; exact hq₀ a)
          rwa [one_smul] at h4
        refine ⟨star (q₀ a), F a * star (q₀ a) - star (q₀ a) * E a, fun x => ?_, ⟨-1, Or.inr rfl, by rw [neg_one_smul]; exact h3⟩, ?_⟩
        · refine inverse_equation (hsE a) (hsF a) ?_
          have h4 := heq a ((g a).symm x)
          rwa [Equiv.apply_symm_apply] at h4
        · rw [_root_.map_sub, _root_.map_mul, _root_.map_mul, hE, hF, h3, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
            neg_add_eq_sub, ← neg_sub, offset_mul hH]
    intro t ht Y K hK
    have h3 := card_edges_le_of_reduces p h2 hred (j.injective.comp r.injective) (Y.image fun x => t⁻¹ • x)
      (K.image fun e : EuclideanSpace ℝ (Fin 3) × A => (t⁻¹ • e.1, e.2)) fun e' he' => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
        obtain ⟨h4, h5⟩ := hK e he
        refine ⟨Finset.mem_image_of_mem _ h4, Finset.mem_image.2 ⟨_, h5, ?_⟩⟩
        rw [hg, map_smul, smul_add, inv_smul_smul₀ ht]
    have hinj : Function.Injective fun x : EuclideanSpace ℝ (Fin 3) => t⁻¹ • x := smul_right_injective _ (inv_ne_zero ht)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ fun e e' h4 =>
      Prod.ext (hinj (Prod.mk.inj h4).1) (Prod.mk.inj h4).2] at h3
    have h4 : M + 1 < p := (le_max_left _ _).trans_lt hpM
    rcases Nat.le_total K.card Y.card with h5 | h5
    · exact Nat.mul_le_mul (Nat.le_succ M) h5
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h5
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      rw [hd] at h3 ⊢
      rw [Nat.add_sub_cancel] at h3
      have h6 : n * d ≤ Y.card := by nlinarith
      have h7 : M * d ≤ n * d := Nat.mul_le_mul_right _ (by omega)
      nlinarith

/-- **Lemma 13 (the edge count in three dimensions).** Rotations of space and vectors can be approximated by rational ones so that
every finite graph of the motions `x ↦ ρ x + t σ` has at most `1 + 1 / M` times as many edges as vertices, for all scales `t ≠ 0`. -/
theorem lemma13 (R : A → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (hR : ∀ a, detOf (R a) = 1)
    (τ : A → EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) {M : ℕ} (_ : 1 ≤ M) :
    ∃ (ρ : A → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (σ : A → EuclideanSpace ℝ (Fin 3)),
      (∀ a, ρ a ∈ ratRotations 3 ∧ σ a ∈ ratPoints (Fin 3)) ∧
      (∀ a, (∀ x, ‖x‖ ≤ 1 → ‖ρ a x - R a x‖ < ε) ∧ ‖σ a - τ a‖ < ε) ∧
      ∀ t : ℝ, t ≠ 0 → ∀ (Y : Finset (EuclideanSpace ℝ (Fin 3))) (K : Finset (EuclideanSpace ℝ (Fin 3) × A)),
        (∀ e ∈ K, e.1 ∈ Y ∧ ρ e.2 e.1 + t • σ e.2 ∈ Y) → M * K.card ≤ (M + 1) * Y.card := by
  choose Q hQ hRQ using fun a => exists_rotQ (hR a)
  -- the rotations are close if the quaternions are close
  have h1 : ∀ a, ∃ η > 0, ∀ q : ℍ[ℝ], ‖q - Q a‖ < η → ∀ x, ‖x‖ ≤ 1 → ‖rotQ q x - R a x‖ < ε := by
    intro a
    have h2 : ∀ᶠ q in nhds (Q a), ∀ i : Fin 3, ‖rotQ q (EuclideanSpace.single i 1) - R a (EuclideanSpace.single i 1)‖ < ε / 4 := by
      rw [Filter.eventually_all]
      intro i
      have h3 := tendsto_rotQ (hQ a) (Filter.tendsto_id (x := nhds (Q a))) (EuclideanSpace.single i 1)
      rw [tendsto_iff_norm_sub_tendsto_zero, ← hRQ a] at h3
      exact h3.eventually_lt_const (by positivity)
    obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨η, hη, fun q hq x hx => ?_⟩
    have h4 := h3 (y := q) (by rwa [dist_eq_norm])
    have h5 : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have h6 : ∀ i, |x i| ≤ 1 := fun i => (PiLp.norm_apply_le x i).trans hx
    calc ‖rotQ q x - R a x‖ = ‖∑ i, x i • (rotQ q (EuclideanSpace.single i 1) - R a (EuclideanSpace.single i 1))‖ := by
          congr 1
          conv_lhs => rw [h5]
          rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_sub]
      _ ≤ ∑ i, ‖x i • (rotQ q (EuclideanSpace.single i 1) - R a (EuclideanSpace.single i 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ε / 4 := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (h6 i) (h4 i).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ < ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
          linarith
  choose η hη h1 using h1
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, η₀ ≤ ε ∧ ∀ a, η₀ ≤ η a := by
    rcases isEmpty_or_nonempty A with hA | hA
    · exact ⟨ε, hε, le_rfl, fun a => (hA.false a).elim⟩
    · obtain ⟨a, ha⟩ := Finite.exists_min η
      exact ⟨min ε (η a), lt_min hε (hη a), min_le_left _ _, fun b => (min_le_right _ _).trans (ha b)⟩
  obtain ⟨q, σ, h2, h3, h4⟩ := lemma13_quaternions Q τ hη₀ M
  exact ⟨fun a => rotQ (q a), σ, fun a => ⟨rotQ_mem_ratRotations (h2 a).1 (h2 a).2.1, (h2 a).2.2⟩,
    fun a => ⟨h1 a (q a) ((h3 a).1.trans_le (hle.2 a)), (h3 a).2.trans_le hle.1⟩, h4⟩

end Main

end Paper4
