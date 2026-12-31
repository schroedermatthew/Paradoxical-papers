import Paper9.WorldCode
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! §10. Borel finite approximants given by the tail of an injective
binary name. Keep both finiteness and the quantitative class bound. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase
open Embed
variable {X : Type} [MeasurableSpace X]

def Hyperfinite (E : X → X → Prop) :=
  ∃ (R : ℕ → X → X → Prop), (∀ n, Equivalence (R n)) ∧
    (∀ n, MeasurableSet {p : X × X | R n p.1 p.2}) ∧
    (∀ n x, {y | R n x y}.Finite ∧ Nat.card {y | R n x y} ≤ 2^n) ∧
    (∀ n x y, R n x y → R (n+1) x y) ∧ ∀ x y, E x y ↔ ∃ n, R n x y

theorem tails {E : X → X → Prop} {f : X → ℕ → Bool} (m : Measurable f)
    (inj : Function.Injective f) (eq : ∀ x y, E x y ↔ E0 (f x) (f y)) : Hyperfinite E := by
  let R (n : ℕ) (x y : X) := ∀ j ≥ n, f x j = f y j
  refine ⟨R,?_,?_,?_,fun _ _ _ e _ h => e _ (Nat.le_of_succ_le h),eq⟩
  · exact fun n => ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
      fun h k j hj => (h j hj).trans (k j hj)⟩
  · intro n
    rw [show {p : X × X | R n p.1 p.2} =
        ⋂ j : ℕ, ⋂ (_ : n ≤ j), {p : X × X | f p.1 j = f p.2 j} by ext; simp [R]]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    have h := (measurable_pi_apply j).comp m
    exact measurableSet_eq_fun (h.comp measurable_fst) (h.comp measurable_snd)
  · intro n x
    let u (y : {y | R n x y}) (i : Fin n) := f y.val i.val
    have a : Function.Injective u := by
      intro y z h
      refine Subtype.ext (inj (funext fun i => ?_))
      by_cases t : i < n
      · exact congrFun h ⟨i,t⟩
      exact (y.property i (le_of_not_gt t)).symm.trans (z.property i (le_of_not_gt t))
    have fin := Finite.of_injective u a
    exact ⟨fin,(Nat.card_le_card_of_injective _ a).trans (by simp [Nat.card_eq_fintype_card])⟩

def Weiss :=
  ∀ (G X : Type) [Group G] [Countable G] [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    [MulAction G X] [MeasurableConstSMul G X], Amenable G → Hyperfinite (Orbit G (X := X))

end Paper9.UniversalCase
