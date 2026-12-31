import Paper4.CentralLetters

/-!
# Paper 4: rational quaternions with prescribed reductions

Beyond every bound there is a prime for which rational quaternions with a prescribed reduction are dense (`exists_matrix_system`).
With this we choose the central letters.
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- Equation (40), with the prime, valuation ring and square root of −1 fixed in advance. -/
theorem exists_matrix_approx (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (O : ValuationSubring ℝ)
    [CharP (IsLocalRing.ResidueField O) p] (i₁ : ZMod p) (hi₁ : i₁ * i₁ = -1) :
    let j := ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O)
    let hi : j i₁ * j i₁ = -1 := by rw [← _root_.map_mul, hi₁, _root_.map_neg, _root_.map_one]
    ∀ (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (Q : ℍ[ℝ]) (ε : ℝ), 0 < ε →
      ∃ q : ℍ[O], redH hi q = N.map j ∧ IsRatQ (incH O q) ∧ ‖incH O q - Q‖ < ε := by
  intro j hi N Q ε hε
  have hp2 : p ≠ 2 := by omega
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h1)
  let h := (2 : ZMod p)⁻¹
  have hh : h * 2 = 1 := inv_mul_cancel₀ h20
  choose qq zz hz1 hz2 hz3 using fun (t : ZMod p) (x : ℝ) =>
    exists_approx (O := O) hp2 t x (by positivity : 0 < ε / 3)
  change ∀ t x, IsLocalRing.residue O (zz t x) = j t at hz3
  have hz : ∀ t x, |(zz t x : ℝ) - x| < ε / 3 := fun t x => by rw [hz1]; exact hz2 t x
  refine ⟨⟨zz ((N 0 0 + N 1 1) * h) Q.re, zz (-i₁ * (N 0 0 - N 1 1) * h) Q.imI, zz ((N 0 1 - N 1 0) * h) Q.imJ,
    zz (-i₁ * (N 0 1 + N 1 0) * h) Q.imK⟩, ?_, ⟨⟨qq _ _, qq _ _, qq _ _, qq _ _⟩, by ext <;> exact (hz1 _ _).symm⟩, ?_⟩
  · rw [redH_apply]
    simp only [hz3]
    simp only [← _root_.map_mul, ← _root_.map_add, ← _root_.map_sub, ← _root_.map_neg]
    ext a b
    fin_cases a <;> fin_cases b
    · refine congrArg j (?_ : _ = N 0 0)
      linear_combination (-(N 0 0 - N 1 1) * h) * hi₁ + N 0 0 * hh
    · refine congrArg j (?_ : _ = N 0 1)
      linear_combination (-(N 0 1 + N 1 0) * h) * hi₁ + N 0 1 * hh
    · refine congrArg j (?_ : _ = N 1 0)
      linear_combination (-(N 0 1 + N 1 0) * h) * hi₁ + N 1 0 * hh
    · refine congrArg j (?_ : _ = N 1 1)
      linear_combination ((N 0 0 - N 1 1) * h) * hi₁ + N 1 1 * hh
  · have h3 := norm_lt_of_coords (x := incH O ⟨zz ((N 0 0 + N 1 1) * h) Q.re, zz (-i₁ * (N 0 0 - N 1 1) * h) Q.imI,
      zz ((N 0 1 - N 1 0) * h) Q.imJ, zz (-i₁ * (N 0 1 + N 1 0) * h) Q.imK⟩ - Q) (hz _ _) (hz _ _) (hz _ _) (hz _ _)
    linarith

/-- **Matrix systems.** Rational quaternions with a prescribed matrix over the prime field as reduction are dense. -/
theorem exists_matrix_system (n : ℕ) : ∃ (p : ℕ) (_ : Fact p.Prime) (O : ValuationSubring ℝ)
    (_ : CharP (IsLocalRing.ResidueField O) p) (i₀ : IsLocalRing.ResidueField O) (hi : i₀ * i₀ = -1)
    (j : ZMod p →+* IsLocalRing.ResidueField O), n < p ∧ (2 : IsLocalRing.ResidueField O) ≠ 0 ∧
      ∀ (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (Q : ℍ[ℝ]) (ε : ℝ), 0 < ε →
        ∃ q : ℍ[O], redH hi q = N.map j ∧ IsRatQ (incH O q) ∧ ‖incH O q - Q‖ < ε := by
  obtain ⟨p, hp, O, hO, i₁, h, hpn, hp41, hi₁, hh, _⟩ := exists_residue_system n
  set j := ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O) with hj
  have hi : j i₁ * j i₁ = -1 := by rw [← _root_.map_mul, hi₁, _root_.map_neg, _root_.map_one]
  have hH : j h * 2 = 1 := by rw [← map_ofNat j 2, ← _root_.map_mul, hh, _root_.map_one]
  have h2 : (2 : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h3
    rw [h3, mul_zero] at hH
    exact zero_ne_one hH
  exact ⟨p, hp, O, hO, j i₁, hi, j, hpn, h2, exists_matrix_approx p hp41 O i₁ hi₁⟩

variable {C : Type*} [Fintype C]

/-- Quaternions can be approximated by rational ones such that the real part of every nontrivial word is not integral. -/
theorem exists_hyperbolic (n : ℕ) (α : C → ℍ[ℝ]) {ε : ℝ} (hε : 0 < ε) : ∃ (p : ℕ) (_ : Fact p.Prime) (O : ValuationSubring ℝ)
    (_ : CharP (IsLocalRing.ResidueField O) p) (a : C → ℍ[ℝ]), n < p ∧ (∀ c, a c ≠ 0 ∧ IsRatQ (a c) ∧ ‖a c - α c‖ < ε) ∧
      ∀ h : FreeGroup C, h ≠ 1 → (qval (FreeGroup.lift (fun c => sqU (a c)) h)).re ∉ O := by
  obtain ⟨p, hp, O, hO, i₀, hi, j, hpn, -, happ⟩ := exists_matrix_system (max n (2 * Fintype.card C))
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (C × Bool) ≤ Fintype.card (ZMod p) by
    rw [Fintype.card_prod, Fintype.card_bool, ZMod.card]
    have := (le_max_right n (2 * Fintype.card C)).trans hpn.le
    omega)
  choose q hq hrat hnear using fun c => happ (rankOne (r (c, false)) (r (c, true))) (α c) ε hε
  have hq' : ∀ c, redH hi (q c) = rankOne (j (r (c, false))) (j (r (c, true))) := fun c => by
    rw [hq]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rankOne]
  have hroot : Function.Injective (rt (fun c => j (r (c, false))) fun c => j (r (c, true))) := by
    have h1 : ∀ s, rt (fun c => j (r (c, false))) (fun c => j (r (c, true))) s = j (r s) := by
      rintro ⟨c, b⟩
      cases b <;> rfl
    intro s s' hs
    rw [h1, h1] at hs
    exact r.injective (j.injective hs)
  have h0 : ∀ c, incH O (q c) ≠ 0 := fun c h1 => by
    have h2 : q c = 0 := incH_injective (h1.trans (_root_.map_zero _).symm)
    have h3 := hq' c
    rw [h2, _root_.map_zero] at h3
    have h4 := congrFun (congrFun h3 0) 1
    simp [rankOne] at h4
  exact ⟨p, hp, O, hO, fun c => incH O (q c), (le_max_left _ _).trans_lt hpn, fun c => ⟨h0 c, hrat c, hnear c⟩,
    fun h hh => re_notMem hroot hq' h0 hh⟩

/-- **The central letters.** The real parts of the two quaternions of a nontrivial word differ, and none is `1` or `-1`. -/
theorem exists_central (α β : C → ℍ[ℝ]) {ε : ℝ} (hε : 0 < ε) : ∃ a b : C → ℍ[ℝ], (∀ c, a c ≠ 0 ∧ IsRatQ (a c) ∧ ‖a c - α c‖ < ε) ∧
    (∀ c, b c ≠ 0 ∧ IsRatQ (b c) ∧ ‖b c - β c‖ < ε) ∧ ∀ h : FreeGroup C, h ≠ 1 →
      (qval (FreeGroup.lift (fun c => sqU (a c)) h)).re ≠ (qval (FreeGroup.lift (fun c => sqU (b c)) h)).re ∧
      (qval (FreeGroup.lift (fun c => sqU (a c)) h)).re ^ 2 ≠ 1 ∧ (qval (FreeGroup.lift (fun c => sqU (b c)) h)).re ^ 2 ≠ 1 := by
  obtain ⟨p₂, _, O₂, _, b, -, hb, hb'⟩ := exists_hyperbolic 0 β hε
  obtain ⟨n, hn⟩ := exists_quaternion_bound fun c => ((hb c).2.1.sqU (hb c).1)
  obtain ⟨p₁, _, O₁, _, a, hp₁, ha, ha'⟩ := exists_hyperbolic n α hε
  have hsq : ∀ {O : ValuationSubring ℝ} {x : ℝ}, x ∉ O → x ^ 2 ≠ 1 := fun {O x} hx h => by
    rcases mul_eq_zero.1 (show (x - 1) * (x + 1) = 0 by linear_combination h) with h1 | h1
    · exact hx (sub_eq_zero.1 h1 ▸ O.one_mem)
    · exact hx (eq_neg_of_add_eq_zero_left h1 ▸ O.neg_mem _ O.one_mem)
  refine ⟨a, b, ha, hb, fun h hh => ⟨fun h1 => ha' h hh ?_, hsq (ha' h hh), hsq (hb' h hh)⟩⟩
  obtain ⟨Y, hY⟩ := exists_int_word (r := fun c => sqU (b c)) (hn p₁ O₁ hp₁) h
  rw [h1, ← hY]
  exact Y.re.2

/-- Nontrivial words of the central letters fix no nonzero vector. -/
theorem not_fixed_of_re {q r : C → unitQ}
    (h : ∀ h : FreeGroup C, h ≠ 1 → (qval (FreeGroup.lift q h)).re ≠ (qval (FreeGroup.lift r h)).re) (w : FreeGroup C) (hw : w ≠ 1)
    (x : 𝔽) (hx : x ≠ 0) : two4Hom (FreeGroup.lift q w, FreeGroup.lift r w) x ≠ x := fun h1 => h w hw (re_eq_of_fixed hx h1)

end Paper4
