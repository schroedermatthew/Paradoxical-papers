import RandomFinitePartitions.Copies
import RandomFinitePartitions.Round

/-! # §2.2. Control the defect using common copies of each center -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

theorem min_sum {A : Type} {u v : A → ℝ} (p : ∀ a, 0 ≤ u a) (q : ∀ a, 0 ≤ v a)
    (s : HasSum u 1) : HasSum (fun a => min (u a) (v a)) (overlap u v) :=
  (Summable.of_nonneg_of_le (fun c => le_min (p c) (q c))
    (fun _ => min_le_left _ _) s.summable).hasSum

theorem min_le {A : Type} {u v : A → ℝ} (p : ∀ a, 0 ≤ u a) (q : ∀ a, 0 ≤ v a)
    (s : HasSum u 1) : overlap u v ≤ 1 :=
  ((min_sum p q s).summable.tsum_le_tsum (fun _ => min_le_left _ _) s.summable).trans s.tsum_eq.le

theorem min_triangle {A : Type} {u v w : A → ℝ}
    (p : ∀ a, 0 ≤ u a) (q : ∀ a, 0 ≤ v a) (r : ∀ a, 0 ≤ w a)
    (s : HasSum u 1) (t : HasSum v 1) :
    overlap u v + overlap v w ≤ 1 + overlap u w := by
  have a := (min_sum p q s).add (min_sum q r t)
  have b := t.add (min_sum p r s)
  rw [← a.tsum_eq,← b.tsum_eq]
  apply a.summable.tsum_le_tsum _ b.summable
  intro i
  rcases le_total (u i) (w i) with l|l
  · rw [min_eq_left l,add_comm]
    exact add_le_add (min_le_left _ _) (min_le_left _ _)
  rw [min_eq_right l]
  exact add_le_add (min_le_right _ _) (min_le_right _ _)

theorem original (p : Kernel E) (x y : X) :
    overlap (p.p x) (p.p y) = 1 - p.defect x y / 2 := by
  have h := (((p.total x).add (p.total y)).sub (p.summable x y).hasSum).div_const (2:ℝ)
  have e (z : X) : min (p.p x z) (p.p y z) = (p.p x z + p.p y z - |p.p x z - p.p y z|)/2 := by
    rcases le_total (p.p x z) (p.p y z) with l|l
    · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    ring
  exact (tsum_congr e).trans (h.tsum_eq.trans (by unfold Kernel.defect; ring))

variable [StandardBorelSpace X] {B : Geometry E} {r : ℕ}

namespace Palette

/-- Use the middle k offsets of k+2r copies. Every such copy contributes
the same center to both rows, before choosing finite reports. -/
theorem common (U : Palette B r) (p : Kernel E) (k : ℕ)
    {x y : X} (w : y ∈ B.W r x) :
    k * (overlap (p.p x) (p.p y) / ((k+2*r : ℕ):ℝ)) ≤
      overlap (U.row p (k+2*r) x) (U.row p (k+2*r) y) := by
  by_cases z : k+2*r = 0
  · rw [z]
    simp [overlap,row]
  let L := k+2*r
  have m : 0 < L := Nat.pos_of_ne_zero z
  have t := min_sum (U.nonneg p L x) (U.nonneg p L y) (U.total p L m x)
  let v (a : X) := min (p.p x a) (p.p y a)
  have off : Function.support v ⊆ {a | E.r x a} := by
    intro a h
    by_contra n
    have u : ¬ E.r x a := n
    exact h (by unfold v; rw [p.sub _ _ u,min_eq_left (p.pos y a)])
  have h : HasSum (fun a : Neighbor E x => v a.val) (overlap (p.p x) (p.p y)) :=
    (hasSum_subtype_iff_of_support_subset off).mpr (min_sum (p.pos x) (p.pos y) (p.total x))
  have d := replicated (fun a : Neighbor E x => le_min (p.pos x a.val) (p.pos y a.val)) h L k
  refine d.tsum_eq.symm.le.trans (Summable.tsum_le_tsum_of_inj (U.key x r k)
    (U.key_inj x r k) (fun c _ => le_min (U.nonneg _ _ _ _) (U.nonneg _ _ _ _)) ?_
    d.summable t.summable)
  intro a
  let c := U.key x r k a
  have ex := a.1.prop
  have ey := E.trans (B.sub _ _ _ (B.symm w)) ex
  have xy : length B ey ≤ r + length B ex :=
    (le_iff B ey _).mpr (B.triangle (B.symm w) (meet B ex))
  have yx : length B ex ≤ r + length B ey :=
    (le_iff B ex _).mpr (B.triangle w (meet B ey))
  have hc : c.1 = length B ex + r + a.2.val := rfl
  have bx : strip B L c.1 x a.1.val := by rw [interval B ex,hc]; unfold L; omega
  have by' : strip B L c.1 y a.1.val := by rw [interval B ey,hc]; unfold L; omega
  have fx := U.key_fits x r k a
  have fy : U.fits c y a.1.val := ⟨by'.1,rfl⟩
  change min (p.p x a.1.val) (p.p y a.1.val) / L ≤ min (U.row p L x c) (U.row p L y c)
  rw [U.value p fx bx,U.value p fy by']
  exact le_min (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))

theorem bound (U : Palette B r) (p : Kernel E) (k : ℕ)
    {x y : X} (w : y ∈ B.W r x) {δ : ℝ} (d : 0 < δ) (large : (2:ℝ)*r ≤ δ*k) (pos : 0 < k) :
    1 - p.defect x y / 2 - δ ≤
      overlap (U.row p (k+2*r) x) (U.row p (k+2*r) y) := by
  have b := min_le (p.pos x) (p.pos y) (p.total x)
  rw [← original p x y]
  refine le_trans ?_ (U.common p k w)
  have l : 0 < ((k+2*r : ℕ):ℝ) := by
    have : 0 < k+2*r := by omega
    exact_mod_cast this
  rw [← mul_div_assoc,le_div_iff₀ l]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg r),mul_nonneg d.le (Nat.cast_nonneg r)]

end Palette
end RandomFinitePartitions.Coupling
