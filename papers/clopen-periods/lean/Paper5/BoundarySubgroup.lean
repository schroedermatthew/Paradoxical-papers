import Paper5.Boundary

/-!
# Paper 5, Lemma 11. The cyclic kernel in the rank-two free group

Write `k = n + 1`. We use left cosets with representatives `a⁻ⁱ` so
that multiplication on the left updates an offset `i` and a point in
any space with an action of the free group on the proposed generators.
Using the regular action detects all relations among those generators.
-/

noncomputable section

namespace Paper5.Scale

open Paper4

abbrev Base := FreeGroup Bool
abbrev Basis (n : ℕ) := Fin (n + 2)
abbrev Offset (n : ℕ) := Fin (n + 1)

def a : Base := FreeGroup.of true
def b : Base := FreeGroup.of false

def inclusion (n : ℕ) : FreeGroup (Basis n) →* Base :=
  FreeGroup.lift (ladder a b (n + 1))

variable {n : ℕ}

@[simp] theorem incl_zero : inclusion n (FreeGroup.of 0) = a ^ (n + 1) := by
  rw [inclusion, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem incl_succ (i : Offset n) :
    inclusion n (FreeGroup.of i.succ) = a ^ i.val * b * (a ^ i.val)⁻¹ := by
  rw [inclusion, FreeGroup.lift_apply_of]
  rfl

theorem perm_inv {X : Type*} {p : Equiv.Perm X} {x y : X} :
    p⁻¹ x = y ↔ x = p y := p.symm_apply_eq

section Induced

variable (n : ℕ) (Y : Type*) [MulAction (FreeGroup (Basis n)) Y]

def stepA : Equiv.Perm (Offset n × Y) where
  toFun p := Fin.cases (Fin.last n, (FreeGroup.of (0 : Basis n)) • p.2)
    (fun i => (i.castSucc, p.2)) p.1
  invFun p := Fin.lastCases (0, (FreeGroup.of (0 : Basis n))⁻¹ • p.2)
    (fun i => (i.succ, p.2)) p.1
  left_inv := by
    rintro ⟨i, y⟩
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv := by
    rintro ⟨i, y⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

def stepB : Equiv.Perm (Offset n × Y) where
  toFun p := (p.1, FreeGroup.of p.1.succ • p.2)
  invFun p := (p.1, (FreeGroup.of p.1.succ)⁻¹ • p.2)
  left_inv p := by simp
  right_inv p := by simp

def run : Base →* Equiv.Perm (Offset n × Y) :=
  FreeGroup.lift fun t => cond t (stepA n Y) (stepB n Y)

variable {n Y}

theorem run_a : run n Y a = stepA n Y := by rw [run, a, FreeGroup.lift_apply_of]; rfl
theorem run_b : run n Y b = stepB n Y := by rw [run, b, FreeGroup.lift_apply_of]; rfl

theorem run_a_zero (y : Y) :
    run n Y a (0, y) = (Fin.last n, FreeGroup.of (0 : Basis n) • y) := by
  rw [run_a]
  rfl

theorem run_a_succ (i : Fin n) (y : Y) : run n Y a (i.succ, y) = (i.castSucc, y) := by
  rw [run_a]
  rfl

theorem run_b_apply (i : Offset n) (y : Y) : run n Y b (i, y) = (i, FreeGroup.of i.succ • y) := by
  rw [run_b]
  rfl

theorem return_zero (i : Offset n) (y : Y) : run n Y (a ^ i.val) (i, y) = (0, y) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, pow_succ, map_mul, Equiv.Perm.mul_apply, run_a_succ]
    exact ih

theorem run_inclusion (g : FreeGroup (Basis n)) (y : Y) :
    run n Y (inclusion n g) (0, y) = (0, g • y) := by
  induction g using FreeGroup.induction_on generalizing y with
  | one => simp
  | of i =>
    induction i using Fin.cases with
    | zero =>
      rw [incl_zero, pow_succ, map_mul, Equiv.Perm.mul_apply, run_a_zero]
      exact return_zero (Fin.last n) _
    | succ i =>
      rw [incl_succ, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, perm_inv.mpr (return_zero i y).symm,
        run_b_apply, return_zero]
  | inv_of i ih =>
    rw [map_inv, map_inv, perm_inv, ih]
    simp
  | mul g h hg hh =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hh, hg, mul_smul]

end Induced

theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion n) := by
  intro g h he
  have e := run_inclusion g (1 : FreeGroup (Basis n))
  rw [he, run_inclusion] at e
  simpa using e.symm

/-- The group element represented by a state and a reduced word in the new basis. -/
def readState (p : Offset n × FreeGroup (Basis n)) : Base := (a ^ p.1.val)⁻¹ * inclusion n p.2

theorem read_run (g : Base) (p : Offset n × FreeGroup (Basis n)) :
    readState (run n _ g p) = g * readState p := by
  induction g using FreeGroup.induction_on generalizing p with
  | one => simp
  | of i =>
    obtain ⟨j, h⟩ := p
    cases i
    · change readState (run n _ b (j,h)) = b * _
      rw [run_b_apply]
      simp only [readState, smul_eq_mul, map_mul, incl_succ]
      group
    · change readState (run n _ a (j,h)) = a * _
      induction j using Fin.cases with
      | zero =>
        rw [run_a_zero]
        simp only [readState, smul_eq_mul, map_mul, incl_zero, Fin.val_last, Fin.val_zero]
        group
      | succ j =>
        rw [run_a_succ]
        simp only [readState, Fin.val_succ, Fin.val_castSucc]
        group
  | inv_of i ih =>
    apply mul_left_cancel (a := FreeGroup.of i)
    rw [← ih, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply, mul_inv_cancel_left]
  | mul g h hg hh => rw [map_mul, Equiv.Perm.mul_apply, hg, hh, mul_assoc]

theorem normal_form (n : ℕ) (g : Base) :
    ∃ (i : Offset n) (h : FreeGroup (Basis n)), g = (a ^ i.val)⁻¹ * inclusion n h := by
  have e := read_run g (0, (1 : FreeGroup (Basis n)))
  rw [show readState (0, (1 : FreeGroup (Basis n))) = 1 by simp [readState], mul_one] at e
  exact ⟨_, _, e.symm⟩

/-- The quotient homomorphism sending `a` to one and `b` to zero. -/
def degree (n : ℕ) : Base →* Multiplicative (ZMod (n + 1)) :=
  FreeGroup.lift fun t => cond t (Multiplicative.ofAdd 1) 1

@[simp] theorem degree_a : degree n a = Multiplicative.ofAdd 1 := by
  rw [degree, a, FreeGroup.lift_apply_of]; rfl

@[simp] theorem degree_b : degree n b = 1 := by
  rw [degree, b, FreeGroup.lift_apply_of]; rfl

theorem degree_inclusion (g : FreeGroup (Basis n)) : degree n (inclusion n g) = 1 := by
  have e : (degree n).comp (inclusion n) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [MonoidHom.comp_apply, incl_zero, map_pow, degree_a, MonoidHom.one_apply]
      rw [← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_self]
      rfl
    | succ j => simp
  exact DFunLike.congr_fun e g

theorem inclusion_range (n : ℕ) : (inclusion n).range = (degree n).ker := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    exact degree_inclusion h
  · obtain ⟨i, h, rfl⟩ := normal_form n g
    rw [MonoidHom.mem_ker, map_mul, degree_inclusion, mul_one, map_inv, inv_eq_one,
      map_pow, degree_a, ← ofAdd_nsmul, Nat.smul_one_eq_cast]
    intro he
    have hz : (i.val : ZMod (n + 1)) = 0 := congrArg Multiplicative.toAdd he
    have hi := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) i.isLt
    exact ⟨h, by simp [hi]⟩

end Paper5.Scale
