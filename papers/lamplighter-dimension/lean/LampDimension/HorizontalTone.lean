import LampDimension.HorizontalPad

/-! # §4.3. The least recurring color
Following [CJMST, Theorem 4.8(a)], recurrence selects a horizontal
cover at arbitrarily late levels. For a single target radius, local
constancy on the corresponding enlarged box suffices. -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli
namespace Plan
variable {m r : ℕ} {X : Type} [MulAction W X] [MeasurableSpace X]
    {x y z : X} {i : palette m}

variable (L : Plan m r X)

def Recurs (i : palette m) (x : X) := ∀ b : ℕ, ∃ n ≥ b, x ∈ L.U n i

theorem recurring (x : X) : ∃ i, L.Recurs i x := by
  by_contra! none
  unfold Recurs at none
  push Not at none
  choose b hb using none
  obtain ⟨i,h⟩ := L.covers (univ.sup b) x
  exact hb i _ (le_sup (f := b) (mem_univ i)) h

theorem move_recurs (a : Near m (4*r) x y) (h : L.Recurs i x) : L.Recurs i y := by
  intro b
  obtain ⟨n,hn,hx⟩ := h b
  obtain ⟨k,hk,e⟩ := h (n+1)
  exact ⟨k,by omega,L.protect hk hx e (stay ..) a⟩

theorem measurable_recurs [MeasurableConstSMul W X] (i : palette m) :
    Measurable (L.Recurs i) :=
  Measurable.forall fun _ : ℕ => Measurable.exists fun n : ℕ =>
    measurable_const.and (L.bU n i).mem

structure Tone (L : Plan m r X) where
  c : X → palette m
  test : Measurable c
  often : ∀ x, L.Recurs (c x) x
  same : ∀ ⦃x y⦄, Near m (4*r) x y → c x = c y

theorem tone [MeasurableConstSMul W X] : Nonempty (Tone L) := by
  let : Nonempty (palette m) := ⟨Fintype.equivFin (Shade m) (fun _ => ⟨0,by decide⟩)⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat (palette m)
  have ex (x : X) : ∃ j, L.Recurs (e j) x := by
    obtain ⟨i,hi⟩ := L.recurring x
    obtain ⟨j,rfl⟩ := onto i
    exact ⟨j,hi⟩
  obtain ⟨n,b,hn⟩ := first (fun j => L.Recurs (e j))
    (fun _ => L.measurable_recurs _) ex
  refine ⟨⟨e ∘ n,(measurable_of_countable e).comp b,fun x => (hn x).1,?_⟩⟩
  intro x y h
  exact congrArg e (le_antisymm ((hn x).2 _ (L.move_recurs (back h) (hn y).1))
    ((hn y).2 _ (L.move_recurs h (hn x).1)))

namespace Tone
variable {L : Plan m r X} (t : Tone L)

def V (n : ℕ) := {x | x ∈ L.U n (t.c x)}

theorem bV [MeasurableConstSMul W X] (n : ℕ) : MeasurableSet (t.V n) :=
  (vary t.test (f := fun i x => x ∈ L.U n i) (fun i => (L.bU n i).mem)).setOf

theorem divides {n k : ℕ} (lt : n < k) (hx : x ∈ t.V n) (hy : y ∈ t.V k)
    (xy : Near m (4*r) x y) (xz : Near m (4*r) x z) : z ∈ t.V k := by
  change y ∈ L.U k (t.c y) at hy
  change z ∈ L.U k (t.c z)
  rw [← t.same xy] at hy
  rw [← t.same xz]
  exact L.protect lt hx hy xy xz

end Tone
end Plan
end LampDimension.Horizontal
