import LampSpeed.Source
import LampSpeed.Strip

/-! Sections 1, 2, 4. Word length in a Laurent semidirect product. -/

open LaurentPolynomial LampSpeed.Strip
noncomputable section
namespace LampSpeed.Wreath

variable {N : Type} [AddCommGroup N] [Module R N] {r : ℕ}

/-- A word, including the length before reduction. Concatenation may
associate in any way, and both signs of every letter are allowed. -/
inductive Word (gen : Fin r → N) : Wreath N → ℕ → Prop
  | empty : Word gen 1 0
  | forward : Word gen tau 1
  | backward : Word gen tau⁻¹ 1
  | write (i : Fin r) : Word gen (put (gen i)) 1
  | erase (i : Fin r) : Word gen (put (gen i))⁻¹ 1
  | append {x y k l} : Word gen x k → Word gen y l → Word gen (x*y) (k+l)

namespace Word

variable {gen : Fin r → N} {g : Wreath N} {n : ℕ}

theorem reverse (hw : Word gen g n) : Word gen g⁻¹ n := by
  induction hw with
  | empty => rw [inv_one]; exact empty
  | forward => exact backward
  | backward => rw [inv_inv]; exact forward
  | write i => exact erase i
  | erase i => rw [inv_inv]; exact write i
  | append _ _ ih ik => rw [mul_inv_rev, Nat.add_comm]; exact ik.append ih

theorem height (hw : Word gen g n) : g.ht.natAbs ≤ n := by
  induction hw with
  | empty => simp
  | forward | backward => simp [tau, up]
  | write | erase => simp [put]
  | append _ _ ih ik => rw [mul_ht]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ik)

end Word

variable (gen : Fin r → N) (hg : Submodule.span R (Set.range gen) = ⊤)

include hg in
theorem has_word (g : Wreath N) : ∃ n, Word gen g n := by
  apply generate gen hg (fun x => ∃ n, Word gen x n) ⟨0,.empty⟩ _ _ ⟨1,.forward⟩
    (fun i => ⟨1,.write i⟩) g
  · rintro _ _ ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨k+l,hk.append hl⟩
  · rintro _ ⟨k,hk⟩
    exact ⟨k,hk.reverse⟩

open scoped Classical in
def length (g : Wreath N) := Nat.find (has_word gen hg g)

theorem shortest (g : Wreath N) : Word gen g (length gen hg g) := by
  classical
  exact Nat.find_spec (has_word gen hg g)

theorem length_le {g : Wreath N} {n : ℕ} (hw : Word gen g n) : length gen hg g ≤ n := by
  classical
  exact Nat.find_min' (has_word gen hg g) hw

theorem length_zero : length gen hg 1 = 0 :=
  Nat.eq_zero_of_le_zero (length_le gen hg .empty)

theorem length_mul (g h : Wreath N) :
    length gen hg (g*h) ≤ length gen hg g + length gen hg h :=
  length_le gen hg ((shortest gen hg g).append (shortest gen hg h))

theorem length_inv (g : Wreath N) : length gen hg g⁻¹ = length gen hg g := by
  have h (x : Wreath N) := length_le gen hg (shortest gen hg x).reverse
  exact le_antisymm (h g) (by simpa only [inv_inv] using h g⁻¹)

theorem height_le (g : Wreath N) : g.ht.natAbs ≤ length gen hg g :=
  (shortest gen hg g).height

end LampSpeed.Wreath
