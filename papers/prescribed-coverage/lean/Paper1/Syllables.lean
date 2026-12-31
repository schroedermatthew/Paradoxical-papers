import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Paper 1: the elements `a^j b a^(-j)` freely generate a subgroup (Section 9.3, Example)

A nonempty reduced word is a list of nonzero powers of the generators in which neighbors have different
indices. This is the normal form in a free product of infinite cyclic groups.
-/

namespace Paper1

open Monoid Monoid.CoprodI

/-- The free product of the powers of `a` and the powers of `b`. -/
abbrev TwoFactors := CoprodI (fun _ : Bool => FreeGroup Unit)

/-- The powers of `a`. -/
def inA : FreeGroup Unit →* TwoFactors := CoprodI.of (M := fun _ : Bool => FreeGroup Unit) (i := true)

/-- The powers of `b`. -/
def inB : FreeGroup Unit →* TwoFactors := CoprodI.of (M := fun _ : Bool => FreeGroup Unit) (i := false)

/-- The power `a^(j+1)`, or `b^(j+1)`, inside its factor. -/
def genPow (j : ℕ) : FreeGroup Unit := FreeGroup.of () ^ (j + 1)

theorem genPow_injective : Function.Injective genPow := fun j k h => by
  have h1 := congrArg FreeGroup.norm h
  rw [genPow, genPow, FreeGroup.norm_of_pow, FreeGroup.norm_of_pow] at h1
  exact Nat.succ_injective h1

/-- The elements `s_{j+1}` in terms of free products: the `j`-th free factor goes to the powers of `b`,
conjugated by `a^(j+1)`. -/
def conjugateHom (m : ℕ) : CoprodI (fun _ : Fin m => FreeGroup Unit) →* TwoFactors :=
  CoprodI.lift fun j => (MulAut.conj (inA (genPow j))).toMonoidHom.comp inB

theorem conjugateHom_of {m : ℕ} (j : Fin m) (x : FreeGroup Unit) :
    conjugateHom m (CoprodI.of (i := j) x) = inA (genPow j) * inB x * (inA (genPow j))⁻¹ := by
  rw [conjugateHom, CoprodI.lift_of]
  rfl

/-- **Substituting the expressions in `a`, `b`** (Section 9.3, Example). In a nonempty reduced word consecutive
powers with the same index are combined, so consecutive syllables have different indices. The substitution
leaves nonzero powers of `b`, separated by the powers `a^(j'-j)` with `j' ≠ j`. -/
theorem exists_syllables {m : ℕ} {i j : Fin m} (w : NeWord (fun _ : Fin m => FreeGroup Unit) i j) :
    ∃ u : NeWord (fun _ : Bool => FreeGroup Unit) false false,
      conjugateHom m w.prod = inA (genPow i) * u.prod * (inA (genPow j))⁻¹ := by
  induction w with
  | singleton x hx =>
    refine ⟨NeWord.singleton x hx, ?_⟩
    rw [NeWord.prod_singleton, NeWord.prod_singleton]
    exact conjugateHom_of _ x
  | @append i j k l w₁ hne w₂ ih₁ ih₂ =>
    obtain ⟨u₁, h₁⟩ := ih₁
    obtain ⟨u₂, h₂⟩ := ih₂
    have h3 : (genPow j)⁻¹ * genPow k ≠ 1 := fun h =>
      hne (Fin.ext (genPow_injective (inv_mul_eq_one.1 h)))
    have h4 : (NeWord.singleton (M := fun _ : Bool => FreeGroup Unit) (i := true) _ h3).prod =
        (inA (genPow j))⁻¹ * inA (genPow k) := by
      rw [NeWord.prod_singleton, ← map_inv, ← map_mul]
      rfl
    refine ⟨(u₁.append (by decide) (NeWord.singleton (i := true) _ h3)).append (by decide) u₂, ?_⟩
    rw [NeWord.append_prod, map_mul, h₁, h₂, NeWord.append_prod, NeWord.append_prod, h4]
    group

/-- The resulting word does not reduce to the identity. -/
theorem injective_conjugateHom (m : ℕ) : Function.Injective (conjugateHom m) := by
  classical
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  by_contra hne
  have h1 : Word.equiv x ≠ Word.empty := fun h => by
    have h2 := Word.equiv.symm_apply_apply x
    rw [h] at h2
    exact hne (h2.symm.trans Word.prod_empty)
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word _ h1
  have h2 : w.prod = x := by
    rw [NeWord.prod, hw]
    exact Word.equiv.symm_apply_apply x
  obtain ⟨u, hu⟩ := exists_syllables w
  rw [h2, hx] at hu
  -- `u` starts with a power of `b`, but it would be a power of `a`
  have h3 : u.prod = inA ((genPow i)⁻¹ * genPow j) := by
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq]
    exact mul_inv_eq_one.1 hu.symm
  have hinj : Function.Injective (Word.prod : CoprodI.Word (fun _ : Bool => FreeGroup Unit) → _) :=
    Word.equiv.symm.injective
  have hhead := u.toList_head?
  by_cases h4 : (genPow i)⁻¹ * genPow j = 1
  · rw [h4, map_one] at h3
    have h5 : u.toWord = Word.empty := hinj (h3.trans Word.prod_empty.symm)
    exact u.toList_ne_nil (congrArg Word.toList h5)
  · have h5 : u.toWord = (NeWord.singleton (M := fun _ : Bool => FreeGroup Unit) (i := true) _ h4).toWord :=
      hinj (h3.trans (NeWord.prod_singleton (M := fun _ : Bool => FreeGroup Unit) (i := true) _ h4).symm)
    have h6 : u.toList = (NeWord.singleton (M := fun _ : Bool => FreeGroup Unit) (i := true) _ h4).toList :=
      congrArg Word.toList h5
    rw [h6, NeWord.toList_head?] at hhead
    exact Bool.noConfusion (congrArg Sigma.fst (Option.some.inj hhead) : true = false)

end Paper1
