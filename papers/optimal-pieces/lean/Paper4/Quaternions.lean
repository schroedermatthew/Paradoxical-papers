import Paper4.FreeFacts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Paper 4: two quaternions that generate a free group (Lemma 6, first step)

The quaternions `u = (-3 + 4 i) / 5` and `s = (-3 + 4 k) / 5` have norm one. A nonempty reduced word in positive
powers of `u` and `s` and their inverses is never a real number. For this we multiply all letters by five and
compute modulo five. There `q q' q` is a nonzero multiple of `q` unless `q'` is the inverse letter. So no reduced
product vanishes.
-/

namespace Paper4

open Quaternion FreeGroup

/-- Change of the coefficients of integral quaternions. -/
def castH (R : Type*) [CommRing R] : ℍ[ℤ] →+* ℍ[R] where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_mul' p q := by
    ext <;> simp <;> ring

/-- The letters, multiplied by five. The generator `true` stands for `u`, and `false` stands for `s`. -/
def letterZ : Bool × Bool → ℍ[ℤ]
  | (true, true) => ⟨-3, 4, 0, 0⟩
  | (true, false) => ⟨-3, -4, 0, 0⟩
  | (false, true) => ⟨-3, 0, 0, 4⟩
  | (false, false) => ⟨-3, 0, 0, -4⟩

/-- **The identity in the proof of (10).** The conjugate of `Q Q'` is `Q'* Q*`. So `Q Q' + Q'* Q*` is twice the real part of `Q Q'`. We
multiply by `Q` from the right. -/
theorem mul_mul_self (Q Q' : ℍ[ℤ]) : Q * Q' * Q = (2 * (Q * Q').re) • Q - (star Q * Q).re • star Q' := by
  ext <;> simp <;> ring

/-- The letters have norm `25`. -/
theorem re_star_letterZ_mul (t : Bool × Bool) : (star (letterZ t) * letterZ t).re = 25 := by
  obtain ⟨_ | _, _ | _⟩ := t <;> simp [letterZ]

/-- The real parts of the products of two letters. -/
theorem re_letterZ_mul (t t' : Bool × Bool) :
    (letterZ t * letterZ t').re = if t' = t then -7 else if t' = (t.1, !t.2) then 25 else 9 := by
  obtain ⟨_ | _, _ | _⟩ := t <;> obtain ⟨_ | _, _ | _⟩ := t' <;> simp [letterZ]

/-- The letters modulo five. -/
def letter5 (t : Bool × Bool) : ℍ[ZMod 5] := castH (ZMod 5) (letterZ t)

/-- For two letters that are not inverse to each other, `q q' q` is a nonzero multiple of `q` modulo five. -/
theorem letter5_sandwich (t t' : Bool × Bool) (h : t' ≠ (t.1, !t.2)) :
    ∃ κ : ZMod 5, κ ≠ 0 ∧ letter5 t * letter5 t' * letter5 t = κ • letter5 t := by
  refine ⟨((2 * (letterZ t * letterZ t').re : ℤ) : ZMod 5), ?_, ?_⟩
  · rw [re_letterZ_mul, ite_eq_right h]
    split_ifs <;> decide
  · have h1 := congrArg (castH (ZMod 5)) (mul_mul_self (letterZ t) (letterZ t'))
    rw [re_star_letterZ_mul, map_sub, _root_.map_mul, _root_.map_mul, map_zsmul, map_zsmul] at h1
    have h2 : ∀ (n : ℤ) (q : ℍ[ZMod 5]), n • q = ((n : ZMod 5)) • q := fun n q => (Int.cast_smul_eq_zsmul _ n q).symm
    rw [h2, h2, show ((25 : ℤ) : ZMod 5) = 0 by decide, zero_smul, sub_zero] at h1
    exact h1

/-- **Statement (10): no reduced product of letters vanishes modulo five.** Multiply it by its second letter from the left. The result is a
nonzero multiple of the product without the first letter. In the end one letter remains, and its real part is `-3`. -/
theorem word5_ne_zero : ∀ (L : List (Bool × Bool)) (t : Bool × Bool), FreeGroup.IsReduced (t :: L) →
    ((t :: L).map letter5).prod ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro L
  induction L with
  | nil =>
    intro t _ h
    rw [List.map_singleton, List.prod_singleton] at h
    have h1 := congrArg QuaternionAlgebra.re h
    obtain ⟨_ | _, _ | _⟩ := t <;> exact absurd h1 (by decide)
  | cons t' L ih =>
    intro t h h1
    rw [FreeGroup.isReduced_cons_cons] at h
    refine ih t' h.2 ?_
    obtain ⟨κ, hκ, h2⟩ := letter5_sandwich t' t fun h3 => by
      have h4 := h.1 (by rw [h3])
      rw [h3] at h4
      exact Bool.not_ne_self _ h4
    have h3 : κ • ((t' :: L).map letter5).prod = 0 := by
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons] at h1
      rw [List.map_cons, List.prod_cons, ← smul_mul_assoc, ← h2, mul_assoc, mul_assoc, h1, mul_zero]
    exact (smul_eq_zero.1 h3).resolve_left hκ

/-! ### The free group of unit quaternions -/

/-- The unit quaternions `u` (for `true`) and `s` (for `false`), as invertible elements. -/
noncomputable def gen (b : Bool) : ℍ[ℝ]ˣ where
  val := (5 : ℝ)⁻¹ • castH ℝ (letterZ (b, true))
  inv := (5 : ℝ)⁻¹ • castH ℝ (letterZ (b, false))
  val_inv := by
    cases b <;> ext <;> simp [castH, letterZ] <;> norm_num
  inv_val := by
    cases b <;> ext <;> simp [castH, letterZ] <;> norm_num

theorem normSq_gen (b : Bool) : normSq ((gen b : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 := by
  cases b <;> simp [gen, castH, letterZ, normSq_def'] <;> norm_num

/-- A product of letters, multiplied by a power of five, is an integral quaternion. -/
theorem lift_gen_mk (L : List (Bool × Bool)) :
    ((FreeGroup.lift gen (FreeGroup.mk L) : ℍ[ℝ]ˣ) : ℍ[ℝ]) = (5 : ℝ)⁻¹ ^ L.length • castH ℝ (L.map letterZ).prod := by
  rw [FreeGroup.lift_mk]
  induction L with
  | nil => simp
  | cons t L ih =>
    have h1 : ((cond t.2 (gen t.1) (gen t.1)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = (5 : ℝ)⁻¹ • castH ℝ (letterZ t) := by
      obtain ⟨b, _ | _⟩ := t <;> rfl
    rw [List.map_cons, List.prod_cons, Units.val_mul, ih, h1, List.map_cons, List.prod_cons, _root_.map_mul, smul_mul_smul_comm,
      List.length_cons, pow_succ']

theorem normSq_lift_gen (g : FreeGroup Bool) : normSq ((FreeGroup.lift gen g : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of b => rw [FreeGroup.lift_apply_of, normSq_gen]
  | inv_of b ih =>
    have h1 : normSq ((FreeGroup.lift gen (FreeGroup.of b)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
        normSq ((FreeGroup.lift gen (FreeGroup.of b) : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 := by
      rw [← _root_.map_mul, ← Units.val_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, Units.val_one, _root_.map_one]
    rwa [ih, mul_one] at h1
  | mul x y hx hy => rw [_root_.map_mul, Units.val_mul, _root_.map_mul, hx, hy, one_mul]

/-- **A nonempty reduced word in `u` and `s` is never a real number.** Its norm is one, and `5 ^ l` and `-5 ^ l` are divisible by five. -/
theorem lift_gen_not_real {g : FreeGroup Bool} (hg : g ≠ 1) (r : ℝ) : ((FreeGroup.lift gen g : ℍ[ℝ]ˣ) : ℍ[ℝ]) ≠ r := by
  intro h
  have h1 : r = 1 ∨ r = -1 := by
    have h2 := normSq_lift_gen g
    rw [h, normSq_coe, sq] at h2
    exact mul_self_eq_one_iff.1 h2
  obtain ⟨t, L, hL⟩ : ∃ t L, g.toWord = t :: L := by
    rcases h2 : g.toWord with _ | ⟨t, L⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.1 h2) hg
    · exact ⟨t, L, rfl⟩
  have hred : FreeGroup.IsReduced (t :: L) := hL ▸ FreeGroup.isReduced_toWord
  set n := (t :: L).length with hn
  set Z := ((t :: L).map letterZ).prod with hZ
  have hn0 : n ≠ 0 := by simp [hn]
  -- the integral quaternion is `5 ^ n` or its negative
  have h2 : castH ℝ Z = ((5 : ℝ) ^ n * r : ℝ) := by
    have h3 := lift_gen_mk (t :: L)
    rw [← hL, FreeGroup.mk_toWord, h, hL, ← hn, ← hZ] at h3
    have h4 : castH ℝ Z = (5 : ℝ) ^ n • ((5 : ℝ)⁻¹ ^ n • castH ℝ Z) := by
      rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_smul]
    rw [h4, ← h3, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul]
  -- so it vanishes modulo five
  have h3 : castH (ZMod 5) Z = 0 := by
    have h4 : ∀ m : ℤ, castH ℝ Z = ((m : ℝ) : ℍ[ℝ]) → castH (ZMod 5) Z = ⟨(m : ZMod 5), 0, 0, 0⟩ := by
      intro m hm
      have a1 := congrArg QuaternionAlgebra.re hm
      have a2 := congrArg QuaternionAlgebra.imI hm
      have a3 := congrArg QuaternionAlgebra.imJ hm
      have a4 := congrArg QuaternionAlgebra.imK hm
      simp only [castH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Quaternion.re_coe, Quaternion.imI_coe,
        Quaternion.imJ_coe, Quaternion.imK_coe, Int.cast_inj, Int.cast_eq_zero] at a1 a2 a3 a4
      ext <;> simp [castH, a1, a2, a3, a4]
    rcases h1 with rfl | rfl
    · rw [h4 (5 ^ n) (h2.trans (congrArg _ (by push_cast; ring)))]
      ext <;> simp [show (5 : ZMod 5) = 0 from by decide, hn0]
    · rw [h4 (-5 ^ n) (h2.trans (congrArg _ (by push_cast; ring)))]
      ext <;> simp [show (5 : ZMod 5) = 0 from by decide, hn0]
  -- but reduced products do not vanish
  rw [hZ, map_list_prod, List.map_map] at h3
  exact word5_ne_zero L t hred h3

/-! ### Positive powers of the two quaternions -/

/-- **Reduced words go to reduced words** if the letters are replaced by positive powers. So a nontrivial word does not become trivial. -/
theorem lift_pow_ne_one {e : Bool → ℕ} (he : ∀ b, 1 ≤ e b) {g : FreeGroup Bool} (hg : g ≠ 1) :
    FreeGroup.lift (fun b => (of b : FreeGroup Bool) ^ e b) g ≠ 1 := by
  let long : List (Bool × Bool) → List (Bool × Bool) := fun L => L.flatMap fun t => List.replicate (e t.1) t
  have hhead : ∀ L, (long L).head? = L.head? := by
    rintro (_ | ⟨t, L⟩)
    · rfl
    · obtain ⟨n, hn⟩ : ∃ n, e t.1 = n + 1 := ⟨e t.1 - 1, by have := he t.1; omega⟩
      simp [long, hn, List.replicate_succ]
  have hred : ∀ L, FreeGroup.IsReduced L → FreeGroup.IsReduced (long L) := by
    intro L
    induction L with
    | nil => exact fun _ => FreeGroup.IsReduced.nil
    | cons t L ih =>
      intro h
      refine List.isChain_append.2 ⟨List.isChain_replicate_of_rel _ fun _ => rfl, ih h.tail, fun x hx y hy => ?_⟩
      have h1 : x = t := (List.mem_replicate.1 (List.mem_of_mem_getLast? hx)).2
      change y ∈ (long L).head? at hy
      rw [hhead] at hy
      obtain ⟨L', rfl⟩ : ∃ L', L = y :: L' := List.head?_eq_some_iff.1 hy
      rw [h1]
      exact (FreeGroup.isReduced_cons_cons.1 h).1
  have hmk : ∀ L, FreeGroup.lift (fun b => (of b : FreeGroup Bool) ^ e b) (FreeGroup.mk L) = FreeGroup.mk (long L) := by
    intro L
    induction L with
    | nil => rfl
    | cons t L ih =>
      have h1 : FreeGroup.mk (t :: L) = FreeGroup.mk [t] * FreeGroup.mk L := by rw [mul_mk]; rfl
      have h2 : FreeGroup.lift (fun b => (of b : FreeGroup Bool) ^ e b) (FreeGroup.mk [t]) = FreeGroup.mk [t] ^ e t.1 := by
        obtain ⟨b, _ | _⟩ := t
        · change ((of b : FreeGroup Bool) ^ e b)⁻¹ * 1 = (of b)⁻¹ ^ e b
          rw [mul_one, inv_pow]
        · change (of b : FreeGroup Bool) ^ e b * 1 = of b ^ e b
          rw [mul_one]
      rw [h1, _root_.map_mul, ih, h2, pow_mk, List.flatten_replicate_singleton, mul_mk]
      rfl
  intro h
  rw [← mk_toWord (x := g), hmk, ← toWord_eq_nil_iff, toWord_mk, (hred _ isReduced_toWord).reduce_eq] at h
  have h1 := hhead g.toWord
  rw [h, List.head?_nil] at h1
  exact hg (toWord_eq_nil_iff.1 (List.head?_eq_none_iff.1 h1.symm))

/-- **The homomorphism `ψ`** of the free group on `b` and `σ` to the unit quaternions, with `b ↦ u ^ e b` and
`σ ↦ s ^ e σ`. -/
noncomputable def psi (e : Bool → ℕ) : FreeGroup Bool →* ℍ[ℝ]ˣ := FreeGroup.lift fun b => gen b ^ e b

/-- **No nontrivial element of the free group goes to a real number.** -/
theorem psi_not_real {e : Bool → ℕ} (he : ∀ b, 1 ≤ e b) {g : FreeGroup Bool} (hg : g ≠ 1) (r : ℝ) :
    ((psi e g : ℍ[ℝ]ˣ) : ℍ[ℝ]) ≠ r := by
  have h1 : psi e = (FreeGroup.lift gen).comp (FreeGroup.lift fun b => (of b : FreeGroup Bool) ^ e b) := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    rw [MonoidHom.comp_apply, psi, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, _root_.map_pow, FreeGroup.lift_apply_of]
  rw [h1, MonoidHom.comp_apply]
  exact lift_gen_not_real (lift_pow_ne_one he hg) r

end Paper4
