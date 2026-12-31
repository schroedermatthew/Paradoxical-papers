import FiniteSeries.Charge

/-! # §4.2. Constructing the output and the relations passed to the next round -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls
variable [MeasurableConstSMul G X] [MeasurableEq X]
    (D : Balls G) {m : ℕ} (d s : ℕ) (R : Fin m → Part X)

/-- Equation (6) for the output and all d relations passed on. -/
theorem step (o : D.Overlap X m) (hr : ∀ i, D.Bounded (R i) s) :
    ∃ (P : Fin (d+1) → Part X) (t : ℕ), (∀ j, D.Bounded (P j) t) ∧
      ∀ x y, D.Near s x y → loss P x y ≤ loss R x y := by
  let h := (3*d+1)*s
  obtain ⟨C⟩ := D.cover o (2*h+s)
  have full (j : Fin (d+1)) (x) : ∃ i, D.W R C s j i x := by
    obtain ⟨i,hi⟩ := C.total x
    exact ⟨i,D.enters R C _ _ hi (D.refl _ x)⟩
  choose f mf hf least using fun j : Fin (d+1) =>
    first_piece _ (D.measurable_W R hr C j) (full j)
  let P := fun j => D.components s (f j) (mf j)
  refine ⟨P,C.d+2*h,?_,?_⟩
  · intro j
    apply D.diameter _ _ _ C
    intro x
    obtain ⟨u,hu,e⟩ := D.close R hr C (hf j x)
    exact ⟨u,hu,e.mono (Nat.mul_le_mul_right s (by omega))⟩
  intro x y n
  let witness := fun (j : Fin (d+1)) (i : Fin m) =>
    ¬ (D.W R C s j i x ↔ D.W R C s j i y)
  apply charge R P x y witness
  · intro j sep
    by_contra! no
    have iff (i) : D.W R C s j i x ↔ D.W R C s j i y := not_not.mp (no i)
    have eq := le_antisymm (least j x _ ((iff _).mpr (hf j y)))
      (least j y _ ((iff _).mp (hf j x)))
    obtain ⟨g,hg,rfl⟩ := n
    exact sep ⟨1,⟨g,hg⟩,eq,rfl⟩
  · intro j i w e
    apply w
    constructor
    · rintro ⟨z,hz,h⟩
      exact ⟨z,(R i).trans ((R i).symm e) hz,h⟩
    · rintro ⟨z,hz,h⟩
      exact ⟨z,(R i).trans e hz,h⟩
  · intro j k i l w w'
    apply w'
    by_cases e : D.W R C s j i x
    · exact iff_of_true (D.later R hr C e (D.refl s x) l) (D.later R hr C e n l)
    · have e' : D.W R C s j i y := by
        by_contra no
        exact w (iff_of_false e no)
      exact iff_of_true (D.later R hr C e' n.symm l) (D.later R hr C e' (D.refl s y) l)

omit [MeasurableEq X] in
/-- Remove the output at index zero before proceeding. -/
theorem split_loss {k : ℕ} (P : Fin (k+1) → Part X) (x y : X) :
    loss P x y = (if ¬ (P 0).r x y then 1 else 0) + loss (fun i : Fin k => P i.succ) x y := by
  unfold loss
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

end Balls
end FiniteSeries
