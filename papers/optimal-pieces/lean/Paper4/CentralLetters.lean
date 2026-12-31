import Paper4.Parameters

/-!
# Paper 4: the central letters in dimension four

A rational quaternion `a` gives the rational unit quaternion `a * a / N(a)`. We approximate given quaternions by rational ones so
that no nontrivial word of the rotations fixes a nonzero vector. First the right quaternions are chosen hyperbolic at some prime,
and then the left quaternions are hyperbolic at a prime where the right ones are integral (`exists_central`).
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Squares

/-- The unit quaternion `a * a / N(a)`. -/
noncomputable def sqU (a : ℍ[ℝ]) : unitQ := if h : a = 0 then 1 else unitOf a h * unitOf a h

theorem normSq_smul_sqU {a : ℍ[ℝ]} (ha : a ≠ 0) : normSq a • qval (sqU a) = a * a := by
  rw [sqU, dif_neg ha, qval_mul]
  change normSq a • ((‖a‖⁻¹ • a) * (‖a‖⁻¹ • a)) = a * a
  have h1 := norm_ne_zero_iff.2 ha
  rw [smul_mul_smul_comm, smul_smul, normSq_eq_norm_mul_self, show ‖a‖ * ‖a‖ * (‖a‖⁻¹ * ‖a‖⁻¹) = 1 by field_simp, one_smul]

theorem IsRatQ.sqU {a : ℍ[ℝ]} (h : IsRatQ a) (ha : a ≠ 0) : IsRatQ (qval (sqU a)) := by
  obtain ⟨p, rfl⟩ := h
  have h1 := normSq_smul_sqU ha
  have h2 : normSq (mapH (Rat.castHom ℝ) p) = ((normSq p : ℚ) : ℝ) := by
    rw [normSq_def', normSq_def']
    simp [mapH]
  have h3 : normSq (mapH (Rat.castHom ℝ) p) ≠ 0 := normSq_ne_zero.2 ha
  refine ⟨(normSq p)⁻¹ • (p * p), ?_⟩
  have h4 : mapH (Rat.castHom ℝ) ((normSq p)⁻¹ • (p * p)) =
      (normSq (mapH (Rat.castHom ℝ) p))⁻¹ • (mapH (Rat.castHom ℝ) p * mapH (Rat.castHom ℝ) p) := by
    rw [h2, ← _root_.map_mul]
    ext <;> simp [mapH]
  rw [h4, ← h1, inv_smul_smul₀ h3]

/-- Every quaternion is a square. -/
theorem exists_mul_self (P : ℍ[ℝ]) : ∃ A : ℍ[ℝ], A * A = P := by
  by_cases h : ‖P‖ + P.re = 0
  · -- a real number that is not positive
    have h1 : normSq P = P.re ^ 2 := by
      rw [normSq_eq_norm_mul_self, show ‖P‖ = -P.re by linarith]
      ring
    rw [normSq_def'] at h1
    have h2 : P.imI = 0 ∧ P.imJ = 0 ∧ P.imK = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg P.imI, sq_nonneg P.imJ, sq_nonneg P.imK]
    have h3 : 0 ≤ -P.re := by linarith [norm_nonneg P]
    refine ⟨⟨0, Real.sqrt (-P.re), 0, 0⟩, ?_⟩
    ext
    · simp [Real.mul_self_sqrt h3]
    · simp [h2.1]
    · simp [h2.2.1]
    · simp [h2.2.2]
  · have h1 : 0 < ‖P‖ + P.re := by
      refine lt_of_le_of_ne ?_ (Ne.symm h)
      have h2 : |P.re| ≤ ‖P‖ := by
        refine abs_le_of_sq_le_sq ?_ (norm_nonneg P)
        have h3 : normSq P = ‖P‖ ^ 2 := by rw [normSq_eq_norm_mul_self, sq]
        rw [← h3, normSq_def']
        nlinarith [sq_nonneg P.imI, sq_nonneg P.imJ, sq_nonneg P.imK]
      linarith [neg_abs_le P.re]
    have h2 : 0 < 2 * (‖P‖ + P.re) := by linarith
    set c := (Real.sqrt (2 * (‖P‖ + P.re)))⁻¹ with hc
    have h3 : c * c * (2 * (‖P‖ + P.re)) = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
    have h4 : P.re * P.re + P.imI * P.imI + P.imJ * P.imJ + P.imK * P.imK = ‖P‖ * ‖P‖ := by
      rw [← normSq_eq_norm_mul_self, normSq_def']
      ring
    refine ⟨c • (P + (‖P‖ : ℍ[ℝ])), ?_⟩
    rw [smul_mul_smul_comm]
    ext
    · simp
      linear_combination P.re * h3 - c * c * h4
    · simp
      linear_combination P.imI * h3
    · simp
      linear_combination P.imJ * h3
    · simp
      linear_combination P.imK * h3

theorem re_conj (x y : unitQ) : (qval (x * y * x⁻¹)).re = (qval y).re := by
  have h1 := normSq_qval x
  rw [normSq_def'] at h1
  rw [qval_mul, qval_mul, qval_inv]
  simp
  linear_combination (qval y).re * h1

/-- A rotation that fixes a nonzero vector has two quaternions with the same real part. -/
theorem re_eq_of_fixed {p : unitQ × unitQ} {x : 𝔽} (hx : x ≠ 0) (h : two4Hom p x = x) : (qval p.1).re = (qval p.2).re := by
  rw [two4Hom_eq_self] at h
  have h1 : normSq (emb4 x) ≠ 0 := by
    rw [normSq_ne_zero]
    exact fun h2 => hx (emb4_eq_zero.1 h2)
  have h2 : qval p.1 * emb4 x * star (emb4 x) = emb4 x * qval p.2 * star (emb4 x) := by rw [h]
  have h3 := congrArg QuaternionAlgebra.re h2
  rw [normSq_def'] at h1
  refine mul_left_cancel₀ h1 ?_
  simp at h3
  linear_combination h3

end Squares

section Bounds

/-- **Integral rational numbers.** A rational number is integral at `p` exactly if its denominator is prime to `p`. -/
theorem rat_mem_iff {p : ℕ} [Fact p.Prime] {O : ValuationSubring ℝ} [CharP (IsLocalRing.ResidueField O) p] (x : ℚ) :
    (x : ℝ) ∈ O ↔ ¬p ∣ x.den := by
  constructor
  · intro h1 h2
    have h3 : (⟨(x : ℝ), h1⟩ : O) * ((x.den : ℕ) : O) = ((x.num : ℤ) : O) := Subtype.ext (by
      push_cast
      exact_mod_cast Rat.mul_den_eq_num x)
    have h4 := congrArg (IsLocalRing.residue O) h3
    rw [_root_.map_mul, map_natCast, map_intCast, (CharP.cast_eq_zero_iff _ p _).2 h2, mul_zero] at h4
    have h5 : (p : ℤ) ∣ x.num := (CharP.intCast_eq_zero_iff _ p _).1 h4.symm
    have h6 : p ∣ 1 := by
      rw [← x.reduced]
      exact Nat.dvd_gcd (Int.natCast_dvd.1 h5) h2
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h6)
  · intro h1
    have h2 : IsUnit (((x.den : ℕ) : O)) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
      exact h1
    obtain ⟨w, hw⟩ := h2.exists_right_inv
    have h3 : (x : ℝ) = ((((x.num : ℤ) : O) * w : O) : ℝ) := by
      have h4 : ((x.den : ℕ) : ℝ) * (w : ℝ) = 1 := by
        have h5 := congrArg Subtype.val hw
        push_cast at h5
        exact h5
      have h5 : (x : ℝ) * (x.den : ℝ) = x.num := by exact_mod_cast Rat.mul_den_eq_num x
      push_cast
      rw [← h5, mul_assoc, h4, mul_one]
    rw [h3]
    exact (((x.num : ℤ) : O) * w).2

/-- Finitely many rational numbers are integral at all large primes. -/
theorem exists_rat_bound {ι : Type*} [Finite ι] (x : ι → ℚ) : ∃ n : ℕ, ∀ (p : ℕ) [Fact p.Prime] (O : ValuationSubring ℝ)
    [CharP (IsLocalRing.ResidueField O) p], n < p → ∀ i, (x i : ℝ) ∈ O := by
  haveI := Fintype.ofFinite ι
  refine ⟨∑ i, (x i).den, fun p _ O _ hn i => ?_⟩
  have h1 : (x i).den < p := (Finset.single_le_sum (f := fun i => (x i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt hn
  exact (rat_mem_iff (x i)).2 fun h2 => absurd (Nat.le_of_dvd (x i).den_pos h2) (not_le.2 h1)

theorem exists_quaternion_bound {ι : Type*} [Finite ι] {X : ι → ℍ[ℝ]} (hX : ∀ i, IsRatQ (X i)) : ∃ n : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (O : ValuationSubring ℝ) [CharP (IsLocalRing.ResidueField O) p], n < p → ∀ i, ∃ Y : ℍ[O], incH O Y = X i := by
  choose P hP using hX
  obtain ⟨n, hn⟩ := exists_rat_bound fun s : ι × Fin 4 => ![(P s.1).re, (P s.1).imI, (P s.1).imJ, (P s.1).imK] s.2
  refine ⟨n, fun p _ O _ h i => ⟨⟨⟨_, hn p O h (i, 0)⟩, ⟨_, hn p O h (i, 1)⟩, ⟨_, hn p O h (i, 2)⟩, ⟨_, hn p O h (i, 3)⟩⟩, ?_⟩⟩
  rw [← hP i]
  ext <;> rfl

/-- Words of integral unit quaternions are integral. -/
theorem exists_int_word {C : Type*} {O : ValuationSubring ℝ} {r : C → unitQ} (hr : ∀ c, ∃ Y : ℍ[O], incH O Y = qval (r c))
    (h : FreeGroup C) : ∃ Y : ℍ[O], incH O Y = qval (FreeGroup.lift r h) := by
  induction h using FreeGroup.induction_on with
  | one => exact ⟨1, by rw [_root_.map_one, _root_.map_one, qval_one]⟩
  | of c =>
    rw [FreeGroup.lift_apply_of]
    exact hr c
  | inv_of c _ =>
    obtain ⟨Y, hY⟩ := hr c
    exact ⟨star Y, by rw [_root_.map_inv, FreeGroup.lift_apply_of, qval_inv, incH_star, hY]⟩
  | mul a b iha ihb =>
    obtain ⟨Y, hY⟩ := iha
    obtain ⟨Y', hY'⟩ := ihb
    exact ⟨Y * Y', by rw [_root_.map_mul, _root_.map_mul, qval_mul, hY, hY']⟩

end Bounds

section Words

variable {C : Type*} {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O} {hi : i₀ * i₀ = -1}
  {u v : C → IsLocalRing.ResidueField O} {q : C → ℍ[O]}

theorem normSq_incH (X : ℍ[O]) : normSq (incH O X) = ((normSq X : O) : ℝ) := by
  rw [normSq_def', normSq_def']
  simp [incH, mapH]

/-- A word of the unit quaternions, multiplied by the norms, is a product of integral quaternions. -/
theorem word_eq (h0 : ∀ c, incH O (q c) ≠ 0) (L : List (C × Bool)) :
    (((L.map fun s => normSq (q s.1)).prod : O) : ℝ) • qval (FreeGroup.lift (fun c => sqU (incH O (q c))) (FreeGroup.mk L)) =
      incH O (L.map fun s => letterQ q s * letterQ q s).prod := by
  rw [FreeGroup.lift_mk]
  induction L with
  | nil => simp [qval_one]
  | cons s L ih =>
    have h1 : ((normSq (q s.1) : O) : ℝ) • qval (cond s.2 (sqU (incH O (q s.1))) (sqU (incH O (q s.1)))⁻¹) =
        incH O (letterQ q s * letterQ q s) := by
      obtain ⟨c, b⟩ := s
      rw [← normSq_incH]
      cases b with
      | true =>
        change normSq (incH O (q c)) • qval (sqU (incH O (q c))) = incH O (q c * q c)
        rw [normSq_smul_sqU (h0 c), _root_.map_mul]
      | false =>
        change normSq (incH O (q c)) • qval (sqU (incH O (q c)))⁻¹ = incH O (star (q c) * star (q c))
        rw [qval_inv, _root_.map_mul, incH_star, ← star_mul, ← normSq_smul_sqU (h0 c), Quaternion.star_smul]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, qval_mul, _root_.map_mul, ← h1,
      ← ih, smul_mul_smul_comm]
    rfl

/-- The reduction of a reduced product of squares. -/
theorem redH_squares (hroot : Function.Injective (rt u v)) (hq : ∀ c, redH hi (q c) = rankOne (u c) (v c)) :
    ∀ (L : List (C × Bool)) (s : C × Bool), FreeGroup.IsReduced (s :: L) → ∃ κ : IsLocalRing.ResidueField O, κ ≠ 0 ∧
      redH hi ((s :: L).map fun s => letterQ q s * letterQ q s).prod =
        κ • rankOne (rt u v (s.1, !s.2)) (rt u v ((s :: L).getLast (List.cons_ne_nil s L))) := by
  have hsq : ∀ s : C × Bool, ∃ κ : IsLocalRing.ResidueField O, κ ≠ 0 ∧ redH hi (letterQ q s * letterQ q s) =
      κ • rankOne (rt u v (s.1, !s.2)) (rt u v s) := by
    intro s
    obtain ⟨κ, hκ, h1⟩ := redH_letterQ hq s
    have h2 : rt u v s - rt u v (s.1, !s.2) ≠ 0 := by
      refine sub_ne_zero.2 fun h3 => ?_
      have h4 := congrArg Prod.snd (hroot h3)
      exact Bool.not_ne_self _ h4.symm
    refine ⟨κ * κ * (rt u v s - rt u v (s.1, !s.2)), mul_ne_zero (mul_ne_zero hκ hκ) h2, ?_⟩
    rw [_root_.map_mul, h1, smul_mul_smul_comm, rankOne_mul, smul_smul]
  intro L
  induction L with
  | nil =>
    intro s _
    obtain ⟨κ, hκ, h1⟩ := hsq s
    exact ⟨κ, hκ, by simpa using h1⟩
  | cons t L ih =>
    intro s h
    rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h
    obtain ⟨κ, hκ, h1⟩ := ih t h.2
    obtain ⟨κ', hκ', h2⟩ := hsq s
    have h3 : rt u v s - rt u v (t.1, !t.2) ≠ 0 := by
      refine sub_ne_zero.2 fun h4 => ?_
      have h5 := hroot h4
      have h6 := h.1 (by rw [h5])
      rw [h5] at h6
      exact Bool.not_ne_self _ h6
    refine ⟨κ' * κ * (rt u v s - rt u v (t.1, !t.2)), mul_ne_zero (mul_ne_zero hκ' hκ) h3, ?_⟩
    rw [List.map_cons, List.prod_cons, _root_.map_mul, h1, h2, smul_mul_smul_comm, rankOne_mul, smul_smul,
      List.getLast_cons (List.cons_ne_nil t L)]

/-- **The real part of a nontrivial word is not integral.** -/
theorem re_notMem (hroot : Function.Injective (rt u v)) (hq : ∀ c, redH hi (q c) = rankOne (u c) (v c)) (h0 : ∀ c, incH O (q c) ≠ 0)
    {h : FreeGroup C} (hne : h ≠ 1) : (qval (FreeGroup.lift (fun c => sqU (incH O (q c))) h)).re ∉ O := by
  -- cyclically reduced words
  have key : ∀ L : List (C × Bool), FreeGroup.IsCyclicallyReduced L → L ≠ [] →
      (qval (FreeGroup.lift (fun c => sqU (incH O (q c))) (FreeGroup.mk L))).re ∉ O := by
    intro L hL hL0 hmem
    obtain ⟨s, L, rfl⟩ := List.exists_cons_of_ne_nil hL0
    obtain ⟨κ, hκ, h1⟩ := redH_squares hroot hq L s hL.1
    set P := ((s :: L).map fun s => letterQ q s * letterQ q s).prod with hP
    have h2 := congrArg QuaternionAlgebra.re (word_eq h0 (s :: L))
    rw [← hP] at h2
    set w := qval (FreeGroup.lift (fun c => sqU (incH O (q c))) (FreeGroup.mk (s :: L))) with hw
    have h3 : (((s :: L).map fun s => normSq (q s.1)).prod : O) * ⟨w.re, hmem⟩ = P.re := Subtype.ext (by simpa [incH, mapH] using h2)
    have h4 : IsLocalRing.residue O (normSq (q s.1)) = 0 := by
      rw [← det_redH (hi := hi), hq, rankOne, det_fin_two_of]
      ring
    have h5 : IsLocalRing.residue O P.re = 0 := by
      rw [← h3, _root_.map_mul, List.map_cons, List.prod_cons, _root_.map_mul, h4, zero_mul, zero_mul]
    have h6 := congrArg Matrix.trace h1
    rw [redH_apply, trace_fin_two_of, h5, trace_smul, rankOne, trace_fin_two_of, smul_eq_mul] at h6
    have h7 : κ * (rt u v ((s :: L).getLast (List.cons_ne_nil s L)) - rt u v (s.1, !s.2)) = 0 := by linear_combination -h6
    have h8 := hroot (sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left hκ))
    have h9 : (s :: L).getLast? = some (s.1, !s.2) := by
      rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil s L), h8]
    exact Bool.not_ne_self _ (hL.2 (s.1, !s.2) h9 s rfl rfl)
  have h1 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically h.toWord
  set A := FreeGroup.reduceCyclically.conjugator h.toWord
  set R := FreeGroup.reduceCyclically h.toWord with hR
  have h2 : h = FreeGroup.mk A * FreeGroup.mk R * (FreeGroup.mk A)⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, h1, FreeGroup.mk_toWord]
  have h3 : R ≠ [] := by
    intro h4
    rw [h4, ← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel] at h2
    exact hne h2
  have h4 := key R (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord) h3
  rwa [h2, _root_.map_mul, _root_.map_mul, _root_.map_inv, re_conj]

end Words

end Paper4
