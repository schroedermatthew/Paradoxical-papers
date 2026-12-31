import FiniteDeadlines.Examples
import Mathlib.GroupTheory.Abelianization.Defs

/-! # §3.3. The hypotheses and conclusion of the metabelian theorem -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open Binary LampSpeed.Phase

def height : W →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd g.height
  map_one' := rfl
  map_mul' _ _ := rfl

theorem metabelian : IsMulCommutative (commutator W) := by
  have zero (a : commutator W) : a.val.height = 0 := by
    have e : a.val ∈ height.ker := Group.Abelianization.commutator_le_ker height a.prop
    exact Multiplicative.ofAdd.injective e
  rw [isMulCommutative_iff]
  intro a b
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  exact Lamp.ext (by simp [mul_lamps,zero,add_comm]) (by simp [zero])

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Repack the increasing union of finite Borel equivalence relations. -/
theorem from_union
    (h : ∃ F : ℕ → X → X → Prop, (∀ n, Equivalence (F n)) ∧
      (∀ n, MeasurableSet {p : X × X | F n p.1 p.2}) ∧
      (∀ n x, {y | F n x y}.Finite) ∧ (∀ n x y, F n x y → F (n+1) x y) ∧
      ∀ x y, MulAction.orbitRel G X x y ↔ ∃ n, F n x y) :
    Hyperfinite G X := by
  obtain ⟨F,eq,b,fin,inc,all⟩ := h
  refine ⟨fun n => ⟨F n,eq n⟩,⟨fun n => ?_,fin,?_,?_⟩,fun {x y} => (all x y).mp⟩
  · exact measurableSet_setOfPred.mp (b n)
  · intro i j le x y e
    induction le with
    | refl => exact e
    | step _ ih => exact inc _ _ _ ih
  exact fun {i x y} e => (all x y).mpr ⟨i,e⟩

variable [Countable G]

def AdmissibleExhaustion (G : Type*) [Group G] [Countable G] :=
  ∃ P : ℕ → Setoid (part G), Tower G P ∧ Exhausts G P ∧ ∀ n, Admissible G (P n)

theorem admissible (hf : Hyperfinite G (part G)) : AdmissibleExhaustion G := by
  obtain ⟨P,t,e,h⟩ := bounded_exhaustion hf
  refine ⟨P,t,e,fun n => ⟨t.test n,fun _ _ h => t.inside h,n+1,fun x => ?_⟩⟩
  rw [← (t.finite n x).cast_ncard_eq]
  exact_mod_cast h n x

end Lattice
end FiniteDeadlines
