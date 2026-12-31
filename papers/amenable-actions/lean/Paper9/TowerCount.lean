import Paper9.TowerMerge

/-! A merger adds the heights and discrepancies of precisely
the attached columns. In particular, controlling the number of
slots per target gives a uniform deterministic height bound. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns.Merge
variable {d : Columns G X} (m : d.Merge E P)

lemma score_eq (z) (h : z ∈ m.result.base) :
    m.result.score A B z = d.score A B z + ∑ x ∈ m.parts z, d.score A B x := by
  unfold score
  rw [m.qty_eq _ h,m.qty_eq _ h,Nat.cast_add,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,
    Finset.sum_sub_distrib]
  omega

lemma height_eq (z) (h : z ∈ m.result.base) :
    m.result.height z = d.height z + ∑ x ∈ m.parts z, d.height x := by
  simpa only [qty,inter_univ,height] using m.qty_eq _ h univ

lemma height_le {H n : ℕ} (bound : ∀ x, d.height x ≤ H) (count : ∀ z, qty d.T z P ≤ n) :
    ∀ x, m.result.height x ≤ (n+1) * H := by
  intro x
  let z := m.result.b.r x
  have h : z ∈ m.result.base := m.result.root x
  have y : (∑ a ∈ m.parts z, d.height a) ≤ ∑ _a ∈ m.parts z, H :=
    Finset.sum_le_sum (fun i _ => bound i)
  rw [Finset.sum_const,smul_eq_mul] at y
  rw [m.result.height_same (m.result.b.move x),m.height_eq z h,Nat.succ_mul,add_comm]
  exact Nat.add_le_add (y.trans (Nat.mul_le_mul_right _ ((m.cap _ h).trans (count _)))) (bound _)

end Columns.Merge
end Paper9.Tower
