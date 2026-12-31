import LampSpeed.StripDefs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.DeriveCountable

/-! Sections 1 and 3. The Laurent semidirect product, its generator test
and injectivity of the endpoints after fixing all auxiliary lamp writes. -/

open LaurentPolynomial Finset
open LampSpeed.Strip
noncomputable section
namespace LampSpeed

structure Wreath (M : Type) where
  lamp : M
  ht : ℤ
  deriving Countable

namespace Wreath

variable {M : Type} [AddCommGroup M] [Module R M]

omit [AddCommGroup M] [Module R M] in
@[ext] lemma ext {a b : Wreath M} (h : a.lamp = b.lamp) (t : a.ht = b.ht) :
    a = b := by cases a; cases b; congr

instance : One (Wreath M) := ⟨⟨0,0⟩⟩
instance : Mul (Wreath M) :=
  ⟨fun g h => ⟨g.lamp + (T g.ht : R) • h.lamp, g.ht + h.ht⟩⟩
instance : Inv (Wreath M) :=
  ⟨fun g => ⟨-((T (-g.ht) : R) • g.lamp), -g.ht⟩⟩

omit [Module R M] in
@[simp] lemma one_ht : (1 : Wreath M).ht = 0 := rfl
omit [Module R M] in
@[simp] lemma one_lamp : (1 : Wreath M).lamp = 0 := rfl
@[simp] lemma mul_ht (g h : Wreath M) : (g*h).ht = g.ht + h.ht := rfl
@[simp] lemma mul_lamp (g h : Wreath M) :
    (g*h).lamp = g.lamp + (T g.ht : R) • h.lamp := rfl
@[simp] lemma inv_ht (g : Wreath M) : (g⁻¹).ht = -g.ht := rfl
@[simp] lemma inv_lamp (g : Wreath M) :
    (g⁻¹).lamp = -((T (-g.ht) : R) • g.lamp) := rfl

instance : Group (Wreath M) := Group.ofLeftAxioms
  (by intro a b c; ext <;> simp only [mul_lamp, mul_ht, T_add, mul_smul, add_assoc, smul_add])
  (by intro a; ext <;> simp)
  (by intro a; ext <;> simp)

def put (z : M) : Wreath M := ⟨z,0⟩
def up (h : ℤ) : Wreath M := ⟨0,h⟩
def tau : Wreath M := up 1
omit [Module R M] in
@[simp] lemma put_zero : put (0:M) = 1 := rfl
omit [Module R M] in
@[simp] lemma up_zero : up 0 = (1:Wreath M) := rfl
@[simp] lemma put_add (x y : M) : put (x+y) = put x * put y := by ext <;> simp [put]
@[simp] lemma up_add (i j : ℤ) : up (i+j) = (up i : Wreath M) * up j := by ext <;> simp [up]
@[simp] lemma put_neg (x : M) : put (-x) = (put x)⁻¹ := by ext <;> simp [put]
@[simp] lemma up_neg (h : ℤ) : up (-h) = (up h : Wreath M)⁻¹ := by ext <;> simp [up]
lemma factor (g : Wreath M) : g = put g.lamp * up g.ht := by ext <;> simp [put, up]
lemma conj (z : M) (h : ℤ) :
    put ((T h : R) • z) = up h * put z * (up h)⁻¹ := by ext <;> simp [put, up]

/-- Checking all generators is enough, without a freeness assumption. -/
theorem generate {r : ℕ} (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤)
    (P : Wreath M → Prop) (one : P 1)
    (prod : ∀ a b, P a → P b → P (a*b)) (flip : ∀ a, P a → P a⁻¹)
    (shift : P tau) (write : ∀ j, P (put (z j))) (g) : P g := by
  have power (n : ℤ) : P (up n) := by
    induction n using Int.induction_on with
    | zero => exact one
    | succ i ih => rw [up_add]; exact prod _ _ ih shift
    | pred i ih => rw [sub_eq_add_neg, up_add, up_neg 1]; exact prod _ _ ih (flip _ shift)
  have mult (x : M) (hx : P (put x)) (n : ℤ) : P (put (n • x)) := by
    induction n using Int.induction_on with
    | zero => simpa using one
    | succ i ih => rw [add_smul, one_smul, put_add]; exact prod _ _ ih hx
    | pred i ih =>
      rw [sub_eq_add_neg, add_smul, neg_smul (1:ℤ), one_smul, put_add, put_neg]
      exact prod _ _ ih (flip _ hx)
  have lamp (x : M) : P (put x) := by
    have h : x ∈ Submodule.span R (Set.range z) := hz.symm ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact write i
    | zero => exact one
    | add x y _ _ hx hy => rw [put_add]; exact prod _ _ hx hy
    | smul a x _ hx =>
      induction a using LaurentPolynomial.induction_on' with
      | add a b h k => rw [add_smul, put_add]; exact prod _ _ h k
      | C_mul_T n a =>
        rw [mul_smul, show LaurentPolynomial.C a = (a : R) by
          simp, Int.cast_smul_eq_zsmul]
        apply mult
        rw [conj]
        exact prod _ _ (prod _ _ (power n) hx) (flip _ (power n))
  rw [factor g]
  exact prod _ _ (lamp _) (power _)

end Wreath
end LampSpeed
