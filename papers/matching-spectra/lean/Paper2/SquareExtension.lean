import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Adjoining a single refinement matrix

We adjoin four generators to a commutative monoid and impose the two
row and two column relations. To see that old elements remain distinct,
test a word after adding an arbitrary context. If its four multiplicities
are balanced, remove as many whole columns as possible. What remains is
a multiple of one row. The resulting value is invariant because replacing
both rows by both columns uses exactly the given equality in the monoid.
-/

noncomputable section

namespace Paper2.SquareExtension

private abbrev Counts := ℕ × ℕ × ℕ × ℕ

private def balanced (k : Counts) : Prop := k.1 + k.2.2.2 = k.2.1 + k.2.2.1

variable {M : Type} [AddCommMonoid M] (a b c d : M)

/-- Counts are in row-major order. With balanced counts, the two
residual row multiplicities are w − y and y − w. -/
private def charge (k : Counts) : M :=
  (k.1 - k.2.2.1) • a + (k.2.2.1 - k.1) • b +
    min k.1 k.2.2.1 • c + min k.2.1 k.2.2.2 • d

private theorem top (he : a + b = c + d) (k : Counts) (h : balanced k) :
    charge a b c d (k + (1,1,0,0)) = charge a b c d k + a := by
  rcases k with ⟨w,x,y,z⟩
  change w + z = x + y at h
  simp only [charge, Prod.fst_add, Prod.snd_add, add_zero]
  by_cases hg : y ≤ w
  · rw [show w + 1 - y = (w - y) + 1 by omega,
        show y - (w + 1) = y - w by omega,
        show min (w + 1) y = min w y by omega,
        show min (x + 1) z = min x z by omega, succ_nsmul]
    ac_rfl
  · rw [show w + 1 - y = w - y by omega,
        show y - w = y - (w + 1) + 1 by omega,
        show min (w + 1) y = min w y + 1 by omega,
        show min (x + 1) z = min x z + 1 by omega]
    simp only [succ_nsmul]
    calc
      _ = (w - y) • a + (y - (w + 1)) • b + min w y • c + min x z • d + (c + d) := by ac_rfl
      _ = _ := by rw [← he]; ac_rfl

private theorem bottom (he : a + b = c + d) (k : Counts) (h : balanced k) :
    charge a b c d (k + (0,0,1,1)) = charge a b c d k + b := by
  rcases k with ⟨w,x,y,z⟩
  change w + z = x + y at h
  simp only [charge, Prod.fst_add, Prod.snd_add, add_zero]
  by_cases hg : w ≤ y
  · rw [show y + 1 - w = (y - w) + 1 by omega,
        show w - (y + 1) = w - y by omega,
        show min w (y + 1) = min w y by omega,
        show min x (z + 1) = min x z by omega, succ_nsmul]
    ac_rfl
  · rw [show y + 1 - w = y - w by omega,
        show w - y = w - (y + 1) + 1 by omega,
        show min w (y + 1) = min w y + 1 by omega,
        show min x (z + 1) = min x z + 1 by omega]
    simp only [succ_nsmul]
    calc
      _ = (w - (y + 1)) • a + (y - w) • b + min w y • c + min x z • d + (c + d) := by ac_rfl
      _ = _ := by rw [← he]; ac_rfl

private theorem left (k : Counts) :
    charge a b c d (k + (1,0,1,0)) = charge a b c d k + c := by
  rcases k with ⟨w,x,y,z⟩
  simp only [charge, Prod.fst_add, Prod.snd_add, add_zero, Nat.add_sub_add_right]
  rw [show min (w + 1) (y + 1) = min w y + 1 by omega, succ_nsmul]
  ac_rfl

private theorem right (k : Counts) :
    charge a b c d (k + (0,1,0,1)) = charge a b c d k + d := by
  rcases k with ⟨w,x,y,z⟩
  simp only [charge, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show min (x + 1) (z + 1) = min x z + 1 by omega, succ_nsmul]
  ac_rfl

private inductive Rule : M × Counts → M × Counts → Prop
  | top : Rule (0, 1,1,0,0) (a, 0)
  | bottom : Rule (0, 0,0,1,1) (b, 0)
  | left : Rule (0, 1,0,1,0) (c, 0)
  | right : Rule (0, 0,1,0,1) (d, 0)

private def square : AddCon (M × Counts) := addConGen (Rule a b c d)

open Classical in
private def test (p : M × Counts) : Prop × Option M :=
  (p = 0, if balanced p.2 then some (p.1 + charge a b c d p.2) else none)

/-- Tests in all additive contexts form a congruence, without any
cancellation requirement on M. -/
private def indistinguishable : AddCon (M × Counts) where
  r x y := ∀ t, test a b c d (t + x) = test a b c d (t + y)
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h g t => (h t).trans (g t)⟩
  add' := by
    intro x y u v h g t
    rw [add_comm x u, ← add_assoc, h, add_assoc, add_comm u y, ← add_assoc, g, add_assoc]

private theorem counts_zero {x y : Counts} (h : x + y = 0) : x = 0 ∧ y = 0 := by
  simpa [Prod.ext_iff, and_assoc, and_left_comm, and_comm] using h

variable (hc : ∀ x y : M, x + y = 0 → x = 0 ∧ y = 0)
include hc

private theorem pair_zero {x y : M × Counts} (h : x + y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨hu, hv⟩ := hc x.1 y.1 (congrArg Prod.fst h)
  obtain ⟨hr, hs⟩ := counts_zero (x := x.2) (y := y.2) (congrArg Prod.snd h)
  exact ⟨Prod.ext hu hr, Prod.ext hv hs⟩

private theorem check_rule {r : Counts} {u : M} (hr : r ≠ 0) (hu : u ≠ 0)
    (hb : balanced r) (hp : ∀ k, balanced k → charge a b c d (k + r) = charge a b c d k + u) :
    indistinguishable a b c d (0, r) (u, 0) := by
  intro p
  apply Prod.ext
  · exact propext (iff_of_false (fun h => hr (congrArg Prod.snd (pair_zero hc h).2))
      (fun h => hu (congrArg Prod.fst (pair_zero hc h).2)))
  · have eb : balanced (p.2 + r) ↔ balanced p.2 := by
      simp only [balanced, Prod.fst_add, Prod.snd_add] at hb ⊢
      omega
    simp only [test, Prod.fst_add, Prod.snd_add, add_zero]
    have eb' : balanced (p.2 + 0) ↔ balanced p.2 := by rw [add_zero]
    by_cases h : balanced p.2
    · simp only [ite_eq_left (eb.mpr h), ite_eq_left (eb'.mpr h), hp _ h, add_assoc, add_comm u]
    · simp only [ite_eq_right (mt eb.mp h), ite_eq_right (mt eb'.mp h)]

private theorem sound (he : a + b = c + d) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc' : c ≠ 0) (hd : d ≠ 0) :
    square a b c d ≤ indistinguishable a b c d := by
  apply AddCon.addConGen_le.mpr
  intro x y h
  cases h with
  | top => exact check_rule a b c d hc (by decide) ha rfl (top a b c d he)
  | bottom => exact check_rule a b c d hc (by decide) hb rfl (bottom a b c d he)
  | left => exact check_rule a b c d hc (by decide) hc' rfl (fun k _ => left a b c d k)
  | right => exact check_rule a b c d hc (by decide) hd rfl (fun k _ => right a b c d k)

private theorem read_test (he : a + b = c + d) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc' : c ≠ 0) (hd : d ≠ 0) {x y : M × Counts}
    (h : (square a b c d).mk' x = (square a b c d).mk' y) :
    test a b c d x = test a b c d y := by
  have rel : square a b c d x y := (square a b c d).eq.mp h
  have hh : indistinguishable a b c d x y := sound a b c d hc he ha hb hc' hd rel
  simpa only [zero_add] using hh 0

private theorem conical (he : a + b = c + d) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc' : c ≠ 0) (hd : d ≠ 0) (u v : (square a b c d).Quotient) :
    u + v = 0 → u = 0 ∧ v = 0 := by
  obtain ⟨x, rfl⟩ := (square a b c d).mk'_surjective u
  obtain ⟨y, rfl⟩ := (square a b c d).mk'_surjective v
  intro h
  rw [← map_add, ← map_zero (square a b c d).mk'] at h
  have eq := read_test a b c d hc he ha hb hc' hd h
  have hz : x + y = 0 ↔ (0 : M × Counts) = 0 := Iff.of_eq (congrArg Prod.fst eq)
  obtain ⟨hx, hy⟩ := pair_zero hc (hz.mpr rfl)
  rw [hx, hy, map_zero]
  exact ⟨rfl, rfl⟩

private theorem faithful (he : a + b = c + d) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc' : c ≠ 0) (hd : d ≠ 0) :
    Function.Injective ((square a b c d).mk'.comp (AddMonoidHom.inl M Counts)) := by
  intro x y h
  have hh : (square a b c d).mk' (x,0) = (square a b c d).mk' (y,0) := h
  have eq := congrArg Prod.snd (read_test a b c d hc he ha hb hc' hd hh)
  simpa [test, balanced, charge] using eq

end Paper2.SquareExtension

namespace Paper2
open SquareExtension

/-- Extend a countable conical monoid to refine one prescribed equality.
If one of the four margins is zero, the original monoid already suffices. -/
theorem extend_square {M : Type} [AddCommMonoid M] [Countable M]
    (hc : ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0) (a b c d : M) (he : a + b = c + d) :
    ∃ (N : Type) (_ : AddCommMonoid N) (_ : Countable N),
      (∀ x y : N, x + y = 0 → x = 0 ∧ y = 0) ∧
      ∃ f : M →+ N, Function.Injective f ∧
        ∃ w x y z : N, w + x = f a ∧ y + z = f b ∧ w + y = f c ∧ x + z = f d := by
  by_cases ha : a = 0
  · subst a
    refine ⟨M, inferInstance, inferInstance, hc, AddMonoidHom.id M, Function.injective_id,
      0, 0, c, d, ?_⟩
    simpa using he.symm
  by_cases hb : b = 0
  · subst b
    refine ⟨M, inferInstance, inferInstance, hc, AddMonoidHom.id M, Function.injective_id,
      c, d, 0, 0, ?_⟩
    simpa using he.symm
  by_cases hc' : c = 0
  · subst c
    refine ⟨M, inferInstance, inferInstance, hc, AddMonoidHom.id M, Function.injective_id,
      0, a, 0, b, ?_⟩
    simpa using he
  by_cases hd : d = 0
  · subst d
    refine ⟨M, inferInstance, inferInstance, hc, AddMonoidHom.id M, Function.injective_id,
      a, 0, b, 0, ?_⟩
    simpa using he
  let R := square a b c d
  have : Countable R.Quotient := R.mk'_surjective.countable
  refine ⟨R.Quotient, inferInstance, inferInstance, conical a b c d hc he ha hb hc' hd,
    R.mk'.comp (AddMonoidHom.inl M Counts), faithful a b c d hc he ha hb hc' hd,
    R.mk' (0,1,0,0,0), R.mk' (0,0,1,0,0), R.mk' (0,0,0,1,0), R.mk' (0,0,0,0,1),
    ?_, ?_, ?_, ?_⟩
  · rw [← map_add, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply]
    apply R.eq.mpr
    simpa [R, square, Prod.mk_add_mk] using
      (AddCon.le_addConGen (r := Rule a b c d) _ _ Rule.top)
  · rw [← map_add, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply]
    apply R.eq.mpr
    simpa [R, square, Prod.mk_add_mk] using
      (AddCon.le_addConGen (r := Rule a b c d) _ _ Rule.bottom)
  · rw [← map_add, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply]
    apply R.eq.mpr
    simpa [R, square, Prod.mk_add_mk] using
      (AddCon.le_addConGen (r := Rule a b c d) _ _ Rule.left)
  · rw [← map_add, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply]
    apply R.eq.mpr
    simpa [R, square, Prod.mk_add_mk] using
      (AddCon.le_addConGen (r := Rule a b c d) _ _ Rule.right)

end Paper2
