import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.Determinant
/-! # §1.1. Euclidean cancellation and the external equal-volume theorem

The mass calculation allows arbitrary tagged Borel pieces. Only the
last step, dropping the tags, invokes the equal-volume theorem of Li.
-/

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
namespace Paper7.Euclidean
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

/-- The input and output tags are part of each piece. -/
def Partition {m k : ℕ} (A : Set (Space d)) (t : Fin k → Fin m)
    (P : Fin k → Set (Space d)) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧
  ∀ a, let U := fun i => if t i = a then P i else ∅
       Pairwise (onFun Disjoint U) ∧ ⋃ i, U i = A

/-- Finite Borel equidecomposition by direct rigid motions on m copies. -/
def Rearrange (m : ℕ) (A B : Set (Space d)) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → Fin m) (P : Fin k → Set (Space d))
    (f : Fin k → Space d ≃ᵃⁱ[ℝ] Space d),
    (∀ i, LinearEquiv.det (f i).linearIsometryEquiv.toLinearEquiv = 1) ∧
    Partition A a P ∧ Partition B b (fun i => f i '' P i)

/-- Sum the disjoint partition at each tag, then forget the tags. -/
theorem Partition.mass {m k : ℕ} {A : Set (Space d)} {t : Fin k → Fin m}
    {P : Fin k → Set (Space d)} (h : Partition A t P) :
    (m : ℝ≥0∞) * volume A = ∑ i, volume (P i) := by
  classical
  have row (a : Fin m) : (∑ i, if t i = a then volume (P i) else 0) = volume A := by
    let U := fun i => if t i = a then P i else ∅
    have ms (i) : MeasurableSet (U i) := by unfold U; split; exact h.1 i; exact MeasurableSet.empty
    have e := measure_iUnion (μ := volume) (h.2 a).1 ms
    rw [(h.2 a).2,tsum_fintype] at e
    simpa [U,apply_ite volume] using e.symm
  calc
    _ = ∑ _a : Fin m, volume A := by simp
    _ = ∑ a, ∑ i, if t i = a then volume (P i) else 0 :=
      Finset.sum_congr rfl (fun a _ => (row a).symm)
    _ = _ := by rw [Finset.sum_comm]; simp

theorem rigid (f : Space d ≃ᵃⁱ[ℝ] Space d) : MeasurePreserving f := by
  have eq : (⇑f) = (fun x => x + f 0) ∘ f.linearIsometryEquiv := by
    funext x
    simpa using f.map_vadd 0 x
  rw [eq]
  exact (measurePreserving_add_right volume (f 0)).comp f.linearIsometryEquiv.measurePreserving

theorem equal_volume {A B : Set (Space d)} {m : ℕ} (pos : 0 < m)
    (h : Rearrange m A B) : volume A = volume B := by
  obtain ⟨k,a,b,P,f,_,u,v⟩ := h
  apply (ENNReal.mul_right_inj (a := (m : ℝ≥0∞)) (by exact_mod_cast pos.ne')
    (ENNReal.natCast_ne_top _)).mp
  rw [u.mass,v.mass]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e := (rigid (f i)).measure_preimage (v.1 i).nullMeasurableSet
  rwa [Set.preimage_image_eq _ (f i).injective] at e

def Body (A : Set (Space d)) : Prop :=
  Bornology.IsBounded A ∧ MeasurableSet A ∧ (interior A).Nonempty

/-- [Li26, Theorem 1.1], restricted to the indicated dimension. -/
def LiInput (d : ℕ) : Prop :=
  3 ≤ d → ∀ A B : Set (Space d), Body A → Body B → volume A = volume B → Rearrange 1 A B

theorem cancel (li : LiInput d) (hd : 3 ≤ d) {A B : Set (Space d)}
    (ha : Body A) (hb : Body B) (h : Rearrange 2 A B) : Rearrange 1 A B :=
  li hd A B ha hb (equal_volume (by decide) h)

end Paper7.Euclidean
