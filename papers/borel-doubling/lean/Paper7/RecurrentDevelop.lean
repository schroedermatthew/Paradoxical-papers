import Mathlib.Algebra.Group.End
import Paper7.RecurrentBase

/-! # Paper 7 §5.1. Extending an older component

A system of permutations on auxiliary states develops to the right
Cayley tree by the universal property of the free group. Along older
generators the states retain the given component, so all its arrows,
including the earlier target tests, are unchanged.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent
variable {A : Type} {n j : ℕ} {p : Plan} {r : Rule}

def visit (σ : ℕ → Equiv.Perm A) (x : A) (g : Γ) := FreeGroup.lift σ g⁻¹ x

theorem visit_one (σ : ℕ → Equiv.Perm A) (x : A) : visit σ x 1 = x := by
  simp [visit]

theorem visit_mul (σ : ℕ → Equiv.Perm A) (x : A) (g h : Γ) :
    visit σ x (g*h) = visit σ (visit σ x g) h := by
  rw [visit,mul_inv_rev,map_mul]
  rfl

theorem visit_true (σ : ℕ → Equiv.Perm A) (x : A) (a : ℕ) :
    visit σ x (edge (a,true)) = (σ a).symm x := by
  change FreeGroup.lift σ (FreeGroup.of a)⁻¹ x = _
  rw [map_inv,FreeGroup.lift_apply_of]
  rfl

theorem visit_false (σ : ℕ → Equiv.Perm A) (x : A) (a : ℕ) :
    visit σ x (edge (a,false)) = σ a x := by
  change FreeGroup.lift σ ((FreeGroup.of a)⁻¹)⁻¹ x = _
  rw [inv_inv,FreeGroup.lift_apply_of]

def blank : Star := ⟨∅,∅,false⟩

structure Extension (A : Type) (n j : ℕ) (p : Plan) (r : Rule) where
  σ : ℕ → Equiv.Perm A
  old : A → Raw
  legal : ∀ x, Through n p j (old x)
  along : ∀ x (a : Slot), a.1 < r.start → ∀ v i,
    old (visit σ x (edge a)) (v,i) = old x (edge a * v,i)
  fresh : A → Star
  sizes : ∀ x, counts n j (fresh x)
  valid : ∀ x, fits r (fresh x)
  sep : ∀ x a, a ∈ (fresh x).out → rev a ∉ (fresh x).inc
  linked : ∀ x a, a ∈ (fresh x).out ↔ a ∈ (fresh (visit σ x (edge a))).inc
  landing : ∀ x, 0 < j → (fresh x).inc.Nonempty → r.target (old x) 1

namespace Extension
variable (E : Extension A n j p r)

def develop (x : A) : Raw := fun a =>
  if a.2 = j then E.fresh (visit E.σ x a.1) else E.old (visit E.σ x a.1) (1,a.2)

theorem along_word (x : A) (w : Word) (h : Before r.start w) (v : Γ) (i : ℕ) :
    E.old (visit E.σ x (FreeGroup.mk w)) (v,i) = E.old x (FreeGroup.mk w * v,i) := by
  induction w generalizing x with
  | nil => rw [← FreeGroup.one_eq_mk,visit_one,one_mul]
  | cons a w ih =>
    have ha := h a (by simp)
    have hw : Before r.start w := fun t ht => h t (List.mem_cons_of_mem a ht)
    have e : FreeGroup.mk (a::w) = edge a * FreeGroup.mk w := rfl
    rw [e,visit_mul,ih _ hw,E.along _ a ha,mul_assoc]

theorem observation (x : A) (v : Γ) (w : Word) (h : Before r.start w) (i : ℕ) (hi : i < j) :
    E.develop x (v * FreeGroup.mk w,i) = E.old (visit E.σ x v) (FreeGroup.mk w,i) := by
  simp only [develop,ite_eq_right hi.ne,visit_mul,E.along_word _ w h,mul_one]

theorem agrees (x : A) : Agrees j r.start (E.develop x) (E.old x) := by
  intro w hw i hi
  simpa only [one_mul,visit_one] using E.observation x 1 w hw i hi

theorem older (prev : Previous j r.start p) (x : A) : Through n p j (E.develop x) := by
  intro i hi
  have old (v) := E.legal (visit E.σ x v) i hi
  have read (v) : E.develop x (v,i) = E.old (visit E.σ x v) (1,i) :=
    ite_eq_right hi.ne
  refine ⟨fun v => by rw [read]; exact (old v).sizes 1,
    fun v => by rw [read]; exact (old v).valid 1,?_,?_,?_⟩
  · intro v a
    rw [read]
    exact (old v).sep 1 a
  · intro v a
    rw [read,read,visit_mul]
    by_cases ha : a.1 < r.start
    · rw [E.along _ a ha,mul_one]
      simpa only [one_mul] using (old v).linked 1 a
    · have ne : a ∉ (p i).slots := fun h => ha ((Rule.mem_slots.mp h).2.trans_le (prev i hi).1)
      exact iff_of_false (fun h => ne (((old v).valid 1).1 h))
        (fun h => ne (((E.legal _ i hi).valid 1).2 h))
  · intro v pos inc a ha
    rw [read] at inc
    obtain ⟨lt,hw⟩ := (prev i hi).2 a ha
    have b : Before r.start a.1 := fun s hs =>
      (hw s hs).trans_le ((Nat.le_add_right _ _).trans (prev i hi).1)
    rw [E.observation _ v a.1 b _ (lt.trans hi)]
    simpa only [one_mul] using (old v).landing 1 pos inc a ha

theorem current (old : r.older j) (x : A) : Legal n j r (E.develop x) := by
  have read (v) : E.develop x (v,j) = E.fresh (visit E.σ x v) := ite_eq_left rfl
  refine ⟨fun v => by rw [read]; exact E.sizes _,
    fun v => by rw [read]; exact E.valid _,?_,?_,?_⟩
  · intro v a
    rw [read]
    exact E.sep _ a
  · intro v a
    rw [read,read,visit_mul]
    exact E.linked _ a
  · intro v pos inc a ha
    rw [read] at inc
    obtain ⟨lt,hw⟩ := old a ha
    rw [E.observation _ v a.1 hw _ lt]
    simpa only [one_mul] using E.landing _ pos inc a ha

end Extension
end Paper7.Recurrent
