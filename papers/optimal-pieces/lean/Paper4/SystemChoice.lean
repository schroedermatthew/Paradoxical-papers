import Paper4.CentralChoice
import Mathlib.Data.Set.Finite.List

/-!
# Paper 4: the letters with translations in dimension four

The central letters are fixed. For a sufficiently large prime `p` we choose rational quaternions and vectors with prescribed
reductions for the other letters, close to given ones. They form a hyperbolic system (`exists_letters`).
-/

namespace Paper4

open Quaternion Matrix
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Affine

/-- The motion `x ↦ p x + σ`, as a permutation. -/
noncomputable def affP (p : unitQ × unitQ) (σ : 𝔽) : Equiv.Perm 𝔽 := (two4Hom p).toEquiv.trans (Equiv.addRight σ)

theorem affP_apply (p : unitQ × unitQ) (σ x : 𝔽) : affP p σ x = two4Hom p x + σ := rfl

theorem isRatQ_emb4 {x : 𝔽} : IsRatQ (emb4 x) ↔ x ∈ ratPoints (Fin 4) := by
  constructor
  · rintro ⟨p, hp⟩ i
    have h0 : ((p.re : ℚ) : ℝ) = x 0 := congrArg QuaternionAlgebra.re hp
    have h1 : ((p.imI : ℚ) : ℝ) = x 1 := congrArg QuaternionAlgebra.imI hp
    have h2 : ((p.imJ : ℚ) : ℝ) = x 2 := congrArg QuaternionAlgebra.imJ hp
    have h3 : ((p.imK : ℚ) : ℝ) = x 3 := congrArg QuaternionAlgebra.imK hp
    fin_cases i
    exacts [⟨_, h0.symm⟩, ⟨_, h1.symm⟩, ⟨_, h2.symm⟩, ⟨_, h3.symm⟩]
  · intro h
    choose y hy using h
    exact ⟨⟨y 0, y 1, y 2, y 3⟩, by ext <;> exact (hy _).symm⟩

theorem IsRatQ.mul {a b : ℍ[ℝ]} (ha : IsRatQ a) (hb : IsRatQ b) : IsRatQ (a * b) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact ⟨p * q, _root_.map_mul _ _ _⟩

theorem two4Hom_mem_ratPoints {p : unitQ × unitQ} (h1 : IsRatQ (qval p.1)) (h2 : IsRatQ (qval p.2)) {x : 𝔽} (hx : x ∈ ratPoints (Fin 4)) :
    two4Hom p x ∈ ratPoints (Fin 4) := by
  rw [← isRatQ_emb4] at hx ⊢
  exact (h1.mul hx).mul h2.star

/-- Words of rational unit quaternions are rational. -/
theorem isRatQ_word {C : Type*} {q : C → unitQ} (h : ∀ c, IsRatQ (qval (q c))) (w : FreeGroup C) :
    IsRatQ (qval (FreeGroup.lift q w)) := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨1, by rw [_root_.map_one, _root_.map_one, qval_one]⟩
  | of c =>
    rw [FreeGroup.lift_apply_of]
    exact h c
  | inv_of c _ =>
    rw [_root_.map_inv, FreeGroup.lift_apply_of, qval_inv]
    exact (h c).star
  | mul a b iha ihb =>
    rw [_root_.map_mul, qval_mul]
    exact iha.mul ihb

end Affine

section Reductions

variable {O : ValuationSubring ℝ} {i₀ : IsLocalRing.ResidueField O} {hi : i₀ * i₀ = -1}

theorem adjugate_rankOne {k : Type*} [CommRing k] (u v : k) : (rankOne u v).adjugate = -rankOne v u := by
  rw [rankOne, rankOne, adjugate_fin_two_of]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mul_comm]

/-- The polar form of two reductions is the reduction of twice a real part. -/
theorem pr_red {X X' : ℍ[ℝ]} {M M' : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)} (h : Red hi X M) (h' : Red hi X' M') :
    ∃ y : O, (y : ℝ) = (X * star X').re ∧ pr M M' = 2 * IsLocalRing.residue O y := by
  obtain ⟨Y, rfl, rfl⟩ := h
  obtain ⟨Y', rfl, rfl⟩ := h'
  refine ⟨(Y * star Y').re, by rw [← incH_star, ← _root_.map_mul]; rfl, ?_⟩
  have h1 := congrArg Matrix.trace (_root_.map_mul (redH hi) Y (star Y'))
  rw [redH_star_eq, redH_apply, trace_fin_two_of, adjugate_fin_two, trace_fin_two] at h1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h1
  rw [pr]
  linear_combination -h1

/-- A hyperbolic letter in both directions. -/
theorem exitLetter_affP {a b c c' : ℍ[O]} {u v : IsLocalRing.ResidueField O} (huv : u ≠ v) (ha0 : incH O a ≠ 0) (hb0 : incH O b ≠ 0)
    (ha : redH hi a = rankOne u v) (hb : redH hi b = 1) {w w' : Fin 2 → IsLocalRing.ResidueField O}
    (hc : rowV u ᵥ* redH hi c = w') (hc' : rowV v ᵥ* redH hi c' = w) {σ : 𝔽}
    (hσ : emb4 σ = incH O c - qval (sqU (incH O a)) * incH O c' * star (qval (sqU (incH O b)))) :
    ExitLetter hi (affP (sqU (incH O a), sqU (incH O b)) σ) u v w ∧
      ExitLetter hi (affP (sqU (incH O a), sqU (incH O b)) σ).symm v u w' := by
  set p : unitQ × unitQ := (sqU (incH O a), sqU (incH O b)) with hp
  have hν : O.valuation (normSq (incH O a) * normSq (incH O b)) < 1 := by
    rw [normSq_incH, normSq_incH, ← MulMemClass.coe_mul, ← O.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff, _root_.map_mul,
      ← det_redH (hi := hi), ha, rankOne, det_fin_two_of]
    ring
  have h1 : ∀ x, emb4 (affP p σ x) - incH O c = qval p.1 * (emb4 x - incH O c') * star (qval p.2) := by
    intro x
    rw [affP_apply, emb4_add, hσ]
    change qval p.1 * emb4 x * star (qval p.2) + (incH O c - qval p.1 * incH O c' * star (qval p.2)) - incH O c = _
    rw [mul_sub, sub_mul]
    abel
  have ea := normSq_smul_sqU ha0
  have eb := normSq_smul_sqU hb0
  have hA : Red hi (incH O a * incH O a) ((v - u) • rankOne u v) := ⟨a * a, _root_.map_mul _ _ _, by rw [_root_.map_mul, ha, rankOne_mul]⟩
  have hB : Red hi (incH O b * incH O b) 1 := ⟨b * b, _root_.map_mul _ _ _, by rw [_root_.map_mul, hb, one_mul]⟩
  refine ⟨⟨normSq (incH O a) * normSq (incH O b), incH O a * incH O a, star (incH O b * incH O b), incH O c, incH O c', v - u, _, _,
    hν, fun x => ?_, sub_ne_zero.2 huv.symm, hA, ?_, ⟨c, rfl, rfl⟩, ⟨c', rfl, rfl⟩, hc'⟩,
    ⟨normSq (incH O a) * normSq (incH O b), star (incH O a * incH O a), incH O b * incH O b, incH O c', incH O c, u - v, _, _,
    hν, fun y => ?_, sub_ne_zero.2 huv, ?_, hB, ⟨c', rfl, rfl⟩, ⟨c, rfl, rfl⟩, hc⟩⟩
  · rw [h1, ← ea, ← eb, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  · have h2 := hB.star
    rwa [adjugate_one] at h2
  · obtain ⟨x, rfl⟩ := (affP p σ).surjective y
    rw [Equiv.symm_apply_apply, h1, ← ea, ← eb, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    calc emb4 x - incH O c' = (star (qval p.1) * qval p.1) * (emb4 x - incH O c') * (star (qval p.2) * qval p.2) := by
          rw [star_qval_mul, star_qval_mul, one_mul, mul_one]
      _ = star (qval p.1) * (qval p.1 * (emb4 x - incH O c') * star (qval p.2)) * qval p.2 := by simp only [mul_assoc]
  · have h2 := hA.star
    rw [adjugate_smul, adjugate_rankOne] at h2
    convert h2 using 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rankOne] <;> ring

end Reductions

section Choice

variable {C B : Type*} [Fintype C] [Fintype B]

theorem finite_norm_lt (L : ℕ) : Finite {h : FreeGroup C // h.norm < L} := by
  have h1 : {h : FreeGroup C | h.norm < L}.Finite :=
    Set.Finite.of_finite_image ((List.finite_length_lt (C × Bool) L).subset (by
      rintro _ ⟨h, hh, rfl⟩
      exact hh)) FreeGroup.toWord_injective.injOn
  exact h1.to_subtype

/-- **The letters with translations.** -/
theorem exists_letters {q r : C → unitQ} (hq : ∀ c, IsRatQ (qval (q c))) (hr : ∀ c, IsRatQ (qval (r c)))
    (hre : ∀ h : FreeGroup C, h ≠ 1 → (qval (FreeGroup.lift q h)).re ≠ (qval (FreeGroup.lift r h)).re ∧
      (qval (FreeGroup.lift q h)).re ^ 2 ≠ 1 ∧ (qval (FreeGroup.lift r h)).re ^ 2 ≠ 1)
    (α β : B → ℍ[ℝ]) (τ : B → 𝔽) {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (a b : B → ℍ[ℝ]) (σ : B → 𝔽), (∀ s, a s ≠ 0 ∧ IsRatQ (a s) ∧ ‖a s - α s‖ < ε) ∧ (∀ s, b s ≠ 0 ∧ IsRatQ (b s) ∧ ‖b s - β s‖ < ε) ∧
      (∀ s, σ s ∈ ratPoints (Fin 4) ∧ ‖σ s - τ s‖ < ε) ∧
      ∃ (O : ValuationSubring ℝ) (i₀ : IsLocalRing.ResidueField O) (hi : i₀ * i₀ = -1)
        (M M' : FreeGroup C → Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)) (ρ : B × Bool → IsLocalRing.ResidueField O)
        (w : B × Bool → Fin 2 → IsLocalRing.ResidueField O), (2 : IsLocalRing.ResidueField O) ≠ 0 ∧
          HyperSystem hi q r (fun s => affP (sqU (a s), sqU (b s)) (σ s)) M M' ρ w L := by
  haveI := finite_norm_lt (C := C) L
  let H := {h : FreeGroup C // h.norm < L}
  haveI : Fintype H := Fintype.ofFinite H
  -- the rational numbers that have to be units
  choose X hX using isRatQ_word hq
  choose X' hX' using isRatQ_word hr
  have hXre : ∀ h, ((X h).re : ℝ) = (qval (FreeGroup.lift q h)).re := fun h => congrArg QuaternionAlgebra.re (hX h)
  have hXre' : ∀ h, ((X' h).re : ℝ) = (qval (FreeGroup.lift r h)).re := fun h => congrArg QuaternionAlgebra.re (hX' h)
  obtain ⟨n₁, hn₁⟩ := exists_quaternion_bound hq
  obtain ⟨n₂, hn₂⟩ := exists_quaternion_bound hr
  obtain ⟨n₃, hn₃⟩ := exists_rat_bound fun s : H × H × Fin 3 => ![((X (s.1.1 * s.2.1.1⁻¹)).re - (X' (s.1.1 * s.2.1.1⁻¹)).re)⁻¹,
    ((X (s.1.1 * s.2.1.1⁻¹)).re ^ 2 - 1)⁻¹, ((X' (s.1.1 * s.2.1.1⁻¹)).re ^ 2 - 1)⁻¹] s.2.2
  let n₄ := Fintype.card (H × H) * 2 + Fintype.card (Fin 3 → H) * 1 + Fintype.card (B × Bool) * (Fintype.card (H × H) * 1)
  let n₅ := Fintype.card (((Fin 3 → H) × (Fin 3 → B × Bool)) ⊕ B × Bool)
  obtain ⟨p, _, O, _, i₀, hi, j, hp, h2, happ⟩ := exists_matrix_system (n₁ + n₂ + n₃ + n₄ + n₅)
  -- the reductions of the words
  have hw₁ : ∀ h, ∃ M, Red hi (qval (FreeGroup.lift q h)) M := fun h => by
    obtain ⟨Y, hY⟩ := exists_int_word (hn₁ p O (by omega)) h
    exact ⟨_, Y, hY, rfl⟩
  have hw₂ : ∀ h, ∃ M, Red hi (qval (FreeGroup.lift r h)) M := fun h => by
    obtain ⟨Y, hY⟩ := exists_int_word (hn₂ p O (by omega)) h
    exact ⟨_, Y, hY, rfl⟩
  choose M hM using hw₁
  choose M' hM' using hw₂
  have hdet : ∀ h, (M h).det = 1 := fun h => (hM h).det_one (normSq_qval _)
  have hdet' : ∀ h, (M' h).det = 1 := fun h => (hM' h).det_one (normSq_qval _)
  -- nonzero rational numbers stay nonzero
  have hunit : ∀ {y : O} {x : ℚ}, (y : ℝ) = x → ((x⁻¹ : ℚ) : ℝ) ∈ O → x ≠ 0 → IsLocalRing.residue O y ≠ 0 := by
    intro y x h1 h3 h4 h5
    have h6 : y * ⟨_, h3⟩ = 1 := Subtype.ext (by
      change (y : ℝ) * ((x⁻¹ : ℚ) : ℝ) = 1
      rw [h1, ← Rat.cast_mul, mul_inv_cancel₀ h4, Rat.cast_one])
    have h7 := congrArg (IsLocalRing.residue O) h6
    rw [_root_.map_mul, h5, zero_mul, _root_.map_one] at h7
    exact zero_ne_one h7
  have hword : ∀ (q : C → unitQ) (h h' : FreeGroup C), (qval (FreeGroup.lift q h) * star (qval (FreeGroup.lift q h'))).re =
      (qval (FreeGroup.lift q (h * h'⁻¹))).re := fun q h h' => by
    rw [_root_.map_mul, _root_.map_inv, qval_mul, qval_inv]
  have hpr : ∀ h h', ∃ y : O, (y : ℝ) = ((X (h * h'⁻¹)).re : ℚ) ∧ pr (M h) (M h') = 2 * IsLocalRing.residue O y := fun h h' => by
    obtain ⟨y, h1, h3⟩ := pr_red (hM h) (hM h')
    exact ⟨y, by rw [h1, hword, hXre], h3⟩
  have hpr' : ∀ h h', ∃ y : O, (y : ℝ) = ((X' (h * h'⁻¹)).re : ℚ) ∧ pr (M' h) (M' h') = 2 * IsLocalRing.residue O y := fun h h' => by
    obtain ⟨y, h1, h3⟩ := pr_red (hM' h) (hM' h')
    exact ⟨y, by rw [h1, hword, hXre'], h3⟩
  have h4 : (4 : IsLocalRing.ResidueField O) ≠ 0 := by
    have h5 : (4 : IsLocalRing.ResidueField O) = 2 * 2 := by norm_num
    rw [h5]
    exact mul_ne_zero h2 h2
  have hne : ∀ {h h' : H}, h ≠ h' → h.1 * h'.1⁻¹ ≠ 1 := fun h1 h3 => h1 (Subtype.ext (mul_inv_eq_one.1 h3))
  obtain ⟨f, v, hf1, hf2, hf3⟩ := exists_parameters j (S := B × Bool) (H := H) (M := fun h => M h.1) (M' := fun h => M' h.1)
    (fun h => hdet _) (fun h => hdet' _)
    (fun h h' hh h1 => by
      obtain ⟨y, h3, h5⟩ := hpr h.1 h'.1
      have h6 : IsLocalRing.residue O (y ^ 2 - 1) ≠ 0 := hunit (x := (X (h.1 * h'.1⁻¹)).re ^ 2 - 1) (by push_cast; rw [h3])
        (hn₃ p O (by omega) (h, h', 1)) (sub_ne_zero.2 fun h7 => (hre _ (hne hh)).2.1 (by rw [← hXre]; exact_mod_cast h7))
      rw [h5] at h1
      refine h6 (mul_left_cancel₀ h4 ?_)
      rw [_root_.map_sub, _root_.map_pow, _root_.map_one]
      linear_combination h1)
    (fun h h' hh h1 => by
      obtain ⟨y, h3, h5⟩ := hpr' h.1 h'.1
      have h6 : IsLocalRing.residue O (y ^ 2 - 1) ≠ 0 := hunit (x := (X' (h.1 * h'.1⁻¹)).re ^ 2 - 1) (by push_cast; rw [h3])
        (hn₃ p O (by omega) (h, h', 2)) (sub_ne_zero.2 fun h7 => (hre _ (hne hh)).2.2 (by rw [← hXre']; exact_mod_cast h7))
      rw [h5] at h1
      refine h6 (mul_left_cancel₀ h4 ?_)
      rw [_root_.map_sub, _root_.map_pow, _root_.map_one]
      linear_combination h1)
    (fun h h' hh h1 => by
      obtain ⟨y, h3, h5⟩ := hpr h.1 h'.1
      obtain ⟨y', h3', h5'⟩ := hpr' h.1 h'.1
      have h6 : IsLocalRing.residue O (y - y') ≠ 0 := hunit (x := (X (h.1 * h'.1⁻¹)).re - (X' (h.1 * h'.1⁻¹)).re)
        (by push_cast; rw [h3, h3']) (hn₃ p O (by omega) (h, h', 0))
        (sub_ne_zero.2 fun h7 => (hre _ (hne hh)).1 (by rw [← hXre, ← hXre']; exact_mod_cast h7))
      rw [h5, h5'] at h1
      refine h6 ?_
      rw [_root_.map_sub, mul_left_cancel₀ h2 h1, sub_self])
    (by rw [ZMod.card]; omega) (by rw [ZMod.card]; omega)
  let ρ : B × Bool → IsLocalRing.ResidueField O := fun s => j (f s)
  let w : B × Bool → Fin 2 → IsLocalRing.ResidueField O := fun s a => j (v s a)
  have hone : (1 : FreeGroup C).norm < L := by
    rw [FreeGroup.norm_one]
    omega
  have hρ : ∀ s s', s ≠ s' → ρ s ≠ ρ s' := by
    intro s s' hs h1
    refine hf1 ⟨1, hone⟩ ⟨1, hone⟩ s s' (fun h3 => hs (Prod.mk.inj h3).2) ?_
    change dt (rowV (ρ s) ᵥ* _) (rowV (ρ s') ᵥ* _) = 0
    rw [h1, dt]
    ring
  -- the quaternions and offsets of the letters
  choose a₀ ha₀ hrat hnear using fun s => happ (rankOne (f (s, false)) (f (s, true))) (α s) ε hε
  choose b₀ hb₀ hrat' hnear' using fun s => happ 1 (β s) ε hε
  choose c₀ hc₀ hratc hnearc using fun s => happ !![0, 0; -v (s, false) 0, -v (s, false) 1] (emb4 (τ s)) (ε / 2) (half_pos hε)
  choose c₁ hc₁ hratc' hnearc' using fun s : B => happ !![0, 0; -v (s, true) 0, -v (s, true) 1] 0 (ε / 2) (half_pos hε)
  have ha₁ : ∀ s, redH hi (a₀ s) = rankOne (ρ (s, false)) (ρ (s, true)) := fun s => by
    rw [ha₀]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [rankOne, ρ]
  have hb₁ : ∀ s, redH hi (b₀ s) = 1 := fun s => by
    rw [hb₀, Matrix.map_one j (_root_.map_zero j) (_root_.map_one j)]
  have hrow : ∀ (x : IsLocalRing.ResidueField O) (z : Fin 2 → ZMod p),
      rowV x ᵥ* (!![0, 0; -z 0, -z 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).map j = fun a => j (z a) := by
    intro x z
    rw [vecMul_two, rowV]
    ext i
    fin_cases i <;> simp
  have ha0 : ∀ s, incH O (a₀ s) ≠ 0 := fun s h1 => by
    have h3 : a₀ s = 0 := incH_injective (h1.trans (_root_.map_zero _).symm)
    have h5 := ha₁ s
    rw [h3, _root_.map_zero] at h5
    have h6 := congrFun (congrFun h5 0) 1
    simp [rankOne] at h6
  have hb0 : ∀ s, incH O (b₀ s) ≠ 0 := fun s h1 => by
    have h3 : b₀ s = 0 := incH_injective (h1.trans (_root_.map_zero _).symm)
    have h5 := hb₁ s
    rw [h3, _root_.map_zero] at h5
    exact zero_ne_one h5
  let σ : B → 𝔽 := fun s => co4 (incH O (c₀ s)) - two4Hom (sqU (incH O (a₀ s)), sqU (incH O (b₀ s))) (co4 (incH O (c₁ s)))
  have hσ : ∀ s, emb4 (σ s) = incH O (c₀ s) - qval (sqU (incH O (a₀ s))) * incH O (c₁ s) * star (qval (sqU (incH O (b₀ s)))) := fun s => by
    rw [emb4_sub, emb4_co4]
    rfl
  refine ⟨fun s => incH O (a₀ s), fun s => incH O (b₀ s), σ, fun s => ⟨ha0 s, hrat s, hnear s⟩, fun s => ⟨hb0 s, hrat' s, hnear' s⟩,
    fun s => ⟨?_, ?_⟩, O, i₀, hi, M, M', ρ, w, h2, ?_⟩
  · exact ratPoints_sub (isRatQ_emb4.1 (by rw [emb4_co4]; exact hratc s)) (two4Hom_mem_ratPoints ((hrat s).sqU (ha0 s))
      ((hrat' s).sqU (hb0 s)) (isRatQ_emb4.1 (by rw [emb4_co4]; exact hratc' s)))
  · have h1 : ‖co4 (incH O (c₀ s)) - τ s‖ < ε / 2 := by
      rw [← norm_emb4, emb4_sub, emb4_co4]
      exact hnearc s
    have h3 : ‖co4 (incH O (c₁ s))‖ < ε / 2 := by
      rw [← norm_emb4, emb4_co4]
      have h5 := hnearc' s
      rwa [sub_zero] at h5
    calc ‖σ s - τ s‖ = ‖(co4 (incH O (c₀ s)) - τ s) - two4Hom (sqU (incH O (a₀ s)), sqU (incH O (b₀ s))) (co4 (incH O (c₁ s)))‖ := by
          congr 1
          change co4 (incH O (c₀ s)) - _ - τ s = _
          abel
      _ ≤ ‖co4 (incH O (c₀ s)) - τ s‖ + ‖two4Hom (sqU (incH O (a₀ s)), sqU (incH O (b₀ s))) (co4 (incH O (c₁ s)))‖ := norm_sub_le _ _
      _ < ε := by
          rw [LinearIsometryEquiv.norm_map]
          linarith
  · exact {
      left := hM
      right := hM'
      letter := fun s => exitLetter_affP (hρ _ _ fun h1 => by simp at h1) (ha0 s) (hb0 s) (ha₁ s) (hb₁ s)
        (by rw [hc₀]; exact hrow _ _) (by rw [hc₁]; exact hrow _ _) (hσ s)
      rows := fun h h' s s' hh hh' h1 => hf1 ⟨h, hh⟩ ⟨h', hh'⟩ s s' fun h3 => h1 (by
        obtain ⟨h5, h6⟩ := Prod.mk.inj h3
        rw [h6, (Subtype.mk.inj h5 : h = h')])
      triples := fun h s hh h1 => hf2 (fun i => ⟨h i, hh i⟩) s fun i i' h3 => h1 (by
        obtain ⟨h5, h6⟩ := Prod.mk.inj h3
        exact Prod.ext (Subtype.mk.inj h5 : h i = h i') h6)
      ne := hf3 }

end Choice

end Paper4
