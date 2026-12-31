import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# The finite cone in Section 10.1

The absorbing value is a single extra point, even when several coordinates overflow.
All addition is inherited from vectors of natural numbers by clipping. The last
results explain exactly what survives an embedding into a refinement cone.
-/

namespace Paper2

/-- Vectors in the box together with the absorbing value. -/
def BoxCone (t d : ℕ) := Option (Fin d → Fin t)

namespace BoxCone

variable {t d : ℕ}

instance : Finite (BoxCone t d) := inferInstanceAs (Finite (Option (Fin d → Fin t)))

/-- The value called p in the paper. -/
def peak : BoxCone t d := none

private def boxed (v : Fin d → Fin t) : BoxCone t d := some v

/-- Crossing even a single threshold gives the absorbing value. -/
def clip (t : ℕ) (x : Fin d → ℕ) : BoxCone t d :=
  if h : ∀ i, x i < t then boxed (fun i => ⟨x i, h i⟩) else peak

instance : Zero (BoxCone t d) := ⟨clip t 0⟩

instance : Add (BoxCone t d) where
  add x y := match x, y with
    | some v, some w => clip t (fun i => (v i).val + (w i).val)
    | _, _ => peak

@[simp] theorem peak_add (x : BoxCone t d) : peak + x = peak := by cases x <;> rfl

@[simp] theorem add_peak (x : BoxCone t d) : x + peak = peak := by cases x <;> rfl

theorem clip_eq_peak {x : Fin d → ℕ} {i : Fin d} (hi : t ≤ x i) :
    clip t x = peak := by
  unfold clip
  exact dite_eq_right (show ¬∀ i, x i < t from fun h => Nat.not_lt.mpr hi (h i))

theorem clip_add (t : ℕ) (x y : Fin d → ℕ) :
    clip t (x + y) = clip t x + clip t y := by
  by_cases hx : ∀ i, x i < t
  · by_cases hy : ∀ i, y i < t
    · conv_rhs => unfold clip
      rw [dite_eq_left hx, dite_eq_left hy]
      rfl
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    rw [clip_eq_peak hi, add_peak]
    exact clip_eq_peak (i := i) (hi.trans (Nat.le_add_left _ _))
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  rw [clip_eq_peak hi, peak_add]
  exact clip_eq_peak (i := i) (hi.trans (Nat.le_add_right _ _))

theorem clip_surjective [NeZero d] (t : ℕ) : Function.Surjective (clip (d := d) t) := by
  intro x
  cases x with
  | none => exact ⟨fun _ => t, clip_eq_peak (i := 0) le_rfl⟩
  | some v =>
    refine ⟨fun i => (v i).val, ?_⟩
    unfold clip
    exact dite_eq_left (show ∀ i, (v i).val < t from fun i => (v i).isLt)

variable [NeZero d]

instance : AddCommMonoid (BoxCone t d) where
  add_assoc a b c := by
    obtain ⟨x, rfl⟩ := clip_surjective t a
    obtain ⟨y, rfl⟩ := clip_surjective t b
    obtain ⟨z, rfl⟩ := clip_surjective t c
    rw [← clip_add, ← clip_add, ← clip_add, ← clip_add, add_assoc]
  add_comm a b := by
    obtain ⟨x, rfl⟩ := clip_surjective t a
    obtain ⟨y, rfl⟩ := clip_surjective t b
    rw [← clip_add, ← clip_add, add_comm]
  zero_add a := by
    obtain ⟨x, rfl⟩ := clip_surjective t a
    change clip t 0 + clip t x = _
    rw [← clip_add, zero_add]
  add_zero a := by
    obtain ⟨x, rfl⟩ := clip_surjective t a
    change clip t x + clip t 0 = _
    rw [← clip_add, add_zero]
  nsmul := nsmulRec

/-- The additive projection from vectors. -/
def project (t d : ℕ) [NeZero d] : (Fin d → ℕ) →+ BoxCone t d where
  toFun := clip t
  map_zero' := rfl
  map_add' := clip_add t

theorem clip_smul (t n : ℕ) (v : Fin d → ℕ) : clip t (n • v) = n • clip t v :=
  map_nsmul (project t d) n v

omit [NeZero d] in
/-- Inside the box, equality detects the original vector, even when the other
vector is not assumed to be inside. -/
theorem clip_inj_of_lt {v w : Fin d → ℕ} (h : ∀ i, v i < t) (e : clip t v = clip t w) :
    v = w := by
  unfold clip at e
  rw [dite_eq_left h] at e
  split at e
  · exact funext fun i => congrArg Fin.val (congrFun (Option.some.inj e) i)
  · contradiction

omit [NeZero d] in
theorem clip_eq_zero [NeZero t] {v : Fin d → ℕ} : clip t v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact (clip_inj_of_lt (v := (0 : Fin d → ℕ)) (fun _ => NeZero.pos t) h.symm).symm
  · rintro rfl
    rfl

theorem conical [NeZero t] (a b : BoxCone t d) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨v, rfl⟩ := clip_surjective t a
  obtain ⟨w, rfl⟩ := clip_surjective t b
  rw [← clip_add, clip_eq_zero] at h
  constructor <;> apply clip_eq_zero.mpr <;> funext i <;>
    have h0 : v i + w i = 0 := congrFun h i <;> simp <;> omega

theorem smul_eq_peak {a : BoxCone t d} (ha : a ≠ 0) : t • a = peak := by
  obtain ⟨v, rfl⟩ := clip_surjective t a
  have hv : ¬∀ i, v i = 0 := fun h => ha (congrArg (clip t) (funext h : v = 0))
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  rw [← clip_smul]
  exact clip_eq_peak (i := i) (by
    rw [Pi.smul_apply, smul_eq_mul]
    exact Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero hi))

theorem simple [NeZero t] {a : BoxCone t d} (ha : a ≠ 0) (b : BoxCone t d) :
    ∃ n : ℕ, 0 < n ∧ ∃ c, b + c = n • a :=
  ⟨t, NeZero.pos t, peak, by rw [smul_eq_peak ha, add_peak]⟩

/-- The unit coordinate vectors a_j. -/
def atom (t : ℕ) (j : Fin d) : BoxCone t d := clip t (fun i => if i = j then 1 else 0)

/-- The total value u. -/
def total (t d : ℕ) : BoxCone t d := clip t (fun _ => 1)

theorem sum_atoms (t : ℕ) : ∑ j : Fin d, atom t j = total t d := by
  change ∑ j : Fin d, project t d (fun i => if i = j then 1 else 0) =
    project t d (fun _ => 1)
  rw [← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply]

theorem atom_saturates (t : ℕ) (j : Fin d) : t • atom t j = peak := by
  rw [atom, ← clip_smul]
  exact clip_eq_peak (i := j) (by simp)

theorem atom_absorbs (t : ℕ) (j : Fin d) :
    t • atom t j + total t d = t • atom t j := by rw [atom_saturates, peak_add]

theorem smul_total (k : ℕ) : k • total t d = clip t (fun _ => k : Fin d → ℕ) := by
  rw [total, ← clip_smul]
  congr 1
  ext
  simp

/-- The exact exclusion of small word counts in Section 10.1. -/
theorem threshold (k : ℕ) :
    k • total t d = (2 * k) • total t d ↔ k = 0 ∨ t ≤ k := by
  rw [smul_total, smul_total]
  rcases le_or_gt t k with h | h
  · have h' : t ≤ 2 * k := by omega
    rw [clip_eq_peak (i := (0 : Fin d)) (x := fun _ => k) h,
      clip_eq_peak (i := (0 : Fin d)) (x := fun _ => 2 * k) h']
    exact iff_of_true rfl (Or.inr h)
  constructor
  · intro e
    have he : k = 2 * k := congrFun (clip_inj_of_lt (fun _ => h) e) 0
    omega
  · rintro (rfl | he)
    · rfl
    · omega

end BoxCone

end Paper2
