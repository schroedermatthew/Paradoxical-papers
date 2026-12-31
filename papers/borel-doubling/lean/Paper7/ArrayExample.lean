import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.CoprodI
import Paper7.Arrays

/-!
# Paper 7, §4.1. An explicit point in the array space

This construction checks nonemptiness directly for the stated free product.
The action is only used to produce an array. The exclusion of other packings
requires a different source action.
-/

open Function

namespace Paper7.Arrays.Example

abbrev Factor := Multiplicative (ZMod 2)
abbrev Γ (n : ℕ) := Monoid.CoprodI (fun _ : Fin (4*n+1) => Factor)
abbrev Alphabet (n : ℕ) := Fin (4*n+2)

def gen : Factor := Multiplicative.ofAdd (1 : ZMod 2)

def step (n : ℕ) : Alphabet n → Γ n :=
  Fin.cases 1 (fun c => Monoid.CoprodI.of (i := c) gen)

private theorem factors : ∀ a : Factor, a = 1 ∨ a = gen := by decide

private theorem square : gen * gen = 1 := by decide

private theorem gen_ne : gen ≠ 1 := by decide

/-- All moves are involutions, including the identity symbol. -/
theorem step_mul_self (n : ℕ) (c : Alphabet n) : step n c * step n c = 1 := by
  cases c using Fin.cases with
  | zero => simp [step]
  | succ i => simp only [step, Fin.cases_succ, ← map_mul, square, map_one]

private def projection (n : ℕ) (c : Fin (4*n+1)) : Γ n →* Factor :=
  Monoid.CoprodI.lift fun i => if c = i then MonoidHom.id Factor else 1

private theorem projection_step (n : ℕ) (c i : Fin (4*n+1)) :
    projection n c (step n i.succ) = if c = i then gen else 1 := by
  simp only [projection, step, Fin.cases_succ, Monoid.CoprodI.lift_of]
  split <;> simp

theorem step_injective (n : ℕ) : Injective (step n) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rename_i j
    have e := congrArg (projection n j) h
    rw [projection_step, ite_eq_left rfl] at e
    simp [step, Ne.symm gen_ne] at e
  · rename_i i
    have e := congrArg (projection n i) h
    rw [projection_step, ite_eq_left rfl] at e
    simp [step, gen_ne] at e
  · rename_i i j
    have e := congrArg (projection n i) h
    rw [projection_step, projection_step, ite_eq_left rfl] at e
    by_cases he : i = j
    · rw [he]
    · rw [ite_eq_right he] at e
      exact (gen_ne e).elim

/-- Words over the finite alphabet represent every element of the free product. -/
theorem step_generates (n : ℕ) : Surjective (fun w : List (Alphabet n) => (w.map (step n)).prod) := by
  intro g
  induction g using Monoid.CoprodI.induction_on with
  | one => exact ⟨[], rfl⟩
  | of i m =>
    rcases factors m with rfl | rfl
    · exact ⟨[], by simp⟩
    · exact ⟨[i.succ], by simp [step]⟩
  | mul x y hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨w ++ v, by simp⟩

theorem countable (n : ℕ) : Countable (Γ n) := (step_generates n).countable

abbrev X := ℕ × Bool

/-- For each remainder and bit, exchange (2m+r,b) with (m,!b).
The two sets are disjoint, and the other points are fixed. -/
def exchange (r : ℕ) (b : Bool) (x : X) : X :=
  if x.2 = b then
    if x.1 % 2 = r then (x.1 / 2, !b) else x
  else (2 * x.1 + r, b)

theorem exchange_sq (r : ℕ) (hr : r < 2) (b : Bool) : Involutive (exchange r b) := by
  rintro ⟨m,t⟩
  cases b <;> cases t <;> simp [exchange] <;> split_ifs <;> simp_all <;> omega

def perm (r : ℕ) (hr : r < 2) (b : Bool) : Equiv.Perm X :=
  ⟨exchange r b, exchange r b, exchange_sq r hr b, exchange_sq r hr b⟩

def factorAction (r : ℕ) (hr : r < 2) (b : Bool) : Factor →* Equiv.Perm X where
  toFun a := if a = 1 then 1 else perm r hr b
  map_one' := by simp
  map_mul' a c := by
    rcases factors a with rfl | rfl <;> rcases factors c with rfl | rfl <;>
      simp [gen_ne, square]
    ext x : 1
    exact (exchange_sq r hr b x).symm

def generatorAction (n : ℕ) (c : Fin (4*n+1)) : Factor →* Equiv.Perm X :=
  factorAction ((c.val / 2) % 2) (by omega) (decide (c.val % 2 = 1))

def action (n : ℕ) : Γ n →* Equiv.Perm X :=
  Monoid.CoprodI.lift (generatorAction n)

local instance (n : ℕ) : MulAction (Γ n) X := MulAction.compHom X (action n)

variable {n : ℕ}

def color (hn : 1 ≤ n) (x : X) : Fin (4*n+1) :=
  ⟨2 * (x.1 % 2) + x.2.toNat, by have := Bool.toNat_le x.2; omega⟩

theorem color_move (hn : 1 ≤ n) (x : X) :
    step n (color hn x).succ • x = (x.1 / 2, !x.2) := by
  rw [MulAction.compHom_smul_def, step, Fin.cases_succ, action, Monoid.CoprodI.lift_of]
  change (generatorAction n (color hn x) gen) x = _
  have hr : ((color hn x).val / 2) % 2 = x.1 % 2 := by
    unfold color
    simp only
    have := Bool.toNat_le x.2
    omega
  have hb : decide ((color hn x).val % 2 = 1) = x.2 := by
    rcases x with ⟨m, _ | _⟩ <;> simp [color]
  simp [generatorAction, factorAction, gen_ne, perm, exchange, hr, hb]

/-- Tag zero provides both output tags zero and one. All remaining input
tags shift up by one and do not move the physical point. -/
def code (hn : 1 ≤ n) : Code (Alphabet n) X n (n+1) :=
  fun p =>
    if p.2.val = 0 then ((color hn p.1).succ, ⟨p.1.1 % 2, by omega⟩)
    else (0, p.2.succ)

def forward (hn : 1 ≤ n) (p : X × Fin n) : X × Fin (n+1) :=
  if p.2.val = 0 then ((p.1.1 / 2, !p.1.2), ⟨p.1.1 % 2, by omega⟩)
  else (p.1, p.2.succ)

def backward (hn : 1 ≤ n) (p : X × Fin (n+1)) : X × Fin n :=
  if h : p.2.val ≤ 1 then ((2*p.1.1 + p.2.val, !p.1.2), ⟨0, hn⟩)
  else (p.1, ⟨p.2.val - 1, by omega⟩)

theorem forward_bijective (hn : 1 ≤ n) : Bijective (forward hn) := by
  refine bijective_iff_has_inverse.mpr ⟨backward hn, ?_, ?_⟩
  · rintro ⟨⟨m,b⟩,i⟩
    simp only [forward, backward]
    split_ifs with h₀ h₁ h₂
    · simp [Fin.ext_iff]
      omega
    · exact (h₁ (show m % 2 ≤ 1 by omega)).elim
    · change i.val + 1 ≤ 1 at h₂
      omega
    · simp
  · rintro ⟨⟨m,b⟩,i⟩
    simp only [forward, backward]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem code_bijective (hn : 1 ≤ n) : Bijective (dispatch (actionCode (step n) (code hn))) := by
  have eq : dispatch (actionCode (step n) (code hn)) = forward hn := by
    funext p
    by_cases h : p.2.val = 0
    · simp [dispatch, actionCode, code, forward, h, color_move]
    · simp [dispatch, actionCode, code, forward, h, step]
  rw [eq]
  exact forward_bijective hn

/-- The universal array space of §4.1 has a point for every positive n. -/
theorem nonempty (n : ℕ) (hn : 1 ≤ n) : Nonempty (Space (step n) n) :=
  ⟨record (step n) (code hn) (code_bijective hn) (0, false)⟩

/-- §4.1 specialized to the precise free product and its alphabet. -/
theorem array_space (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (Space (step n) n) ∧ CompactSpace (Space (step n) n) ∧
    TopologicalSpace.MetrizableSpace (Space (step n) n) ∧
    ZeroDimensionalSpace (Space (step n) n) ∧
    ContinuousConstSMul (Γ n) (Space (step n) n) ∧
    ClopenEquiv (Γ n) (Space (step n) n) n (n+1) := by
  let _ := countable n
  exact ⟨nonempty n hn, inferInstance, inferInstance, inferInstance,
    inferInstance, rearrangement (step n)⟩

end Paper7.Arrays.Example
