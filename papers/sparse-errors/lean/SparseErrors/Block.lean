import SparseErrors.Flow

/-! # §2. The backward transition for one color, including zero denominators -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Accounting
variable {S : Finset G} (R : Approximation X S) (p q : X → ℝ)

def block (x : X) := (S.image (· • x)).filter (R.rel x)

theorem mem_block (x y : X) : y ∈ block R x ↔ R.rel x y :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr (R.moves _ _ h),h⟩⟩

def total (x : X) := ∑ y ∈ block R x, q y

theorem total_same (x y : X) (h : R.rel x y) : total R q x = total R q y := by
  have eq : block R x = block R y := by
    ext z
    rw [mem_block,mem_block]
    exact ⟨R.eqv.trans (R.eqv.symm h),R.eqv.trans h⟩
  rw [total,total,eq]

theorem total_good [MeasurableEq X] [MeasurableConstSMul G X] (hq : Good q) : Good (total R q) := by
  unfold total block
  simp only [Finset.sum_filter]
  apply Good.sites measurable_id S (fun x z => if R.rel x z then q z else 0)
  intro g
  exact Good.branch (R.borel.preimage (measurable_id.prodMk (measurable_const_smul g)))
    (hq.comp (measurable_const_smul _)) Good.zero

def ratio (x y : X) :=
  if R.rel x y then
    if total R q x = 0 then if x = y then (1 : ℝ) else 0 else q y / total R q x
  else 0

theorem ratio_nonneg (nn : ∀ x, 0 ≤ q x) (x y : X) : 0 ≤ ratio R q x y := by
  have ge : 0 ≤ total R q x := Finset.sum_nonneg fun t _ => nn t
  unfold ratio
  split_ifs <;> first | exact zero_le_one | exact le_rfl | exact div_nonneg (nn _) ge

theorem ratio_row (x : X) :
    ∑ y ∈ S.image (· • x), ratio R q x y = 1 := by
  unfold ratio
  rw [← Finset.sum_filter]
  by_cases eq : total R q x = 0
  · simp only [eq,ite_true]
    rw [Finset.sum_ite_eq]
    exact ite_eq_left ((mem_block R _ _).mpr (R.eqv.refl x))
  · simp only [ite_eq_right eq]
    rw [← Finset.sum_div]
    exact div_self eq

theorem ratio_col (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ x, 0 ≤ q x)
    (dec : ∀ x, total R p x ≤ total R q x) (y : X) (T : Finset X) :
    ∑ x ∈ T, p x * ratio R q x y ≤ q y := by
  have within : T.filter (fun x => R.rel x y) ⊆ block R y := fun _ h =>
    (mem_block R _ _).mpr (R.eqv.symm (Finset.mem_filter.mp h).2)
  have nz (x) (_ : x ∈ T) (no : x ∉ T.filter (fun x => R.rel x y)) :
      p x * ratio R q x y = 0 := by
    have e : ¬ R.rel x y := fun h => no (Finset.mem_filter.mpr ⟨‹x ∈ T›,h⟩)
    simp [ratio,e]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) nz]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg within
    (fun i _ _ => mul_nonneg (p0 i) (ratio_nonneg R q q0 _ _)))
  have ge : 0 ≤ total R q y := Finset.sum_nonneg fun t _ => q0 t
  rcases ge.eq_or_lt with bad|good
  · have sum : total R p y = 0 :=
      le_antisymm ((dec y).trans bad.ge) (Finset.sum_nonneg fun t _ => p0 t)
    rw [Finset.sum_eq_zero (fun x hx => ?_)]
    · exact q0 y
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => p0 t)).mp sum x hx
    rw [e,zero_mul]
  have eq : (∑ x ∈ block R y, p x * ratio R q x y) =
      total R p y * (q y / total R q y) := by
    unfold total
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have e := R.eqv.symm ((mem_block R y x).mp hx)
    rw [ratio,ite_eq_left e,total_same R q x y e,ite_eq_right good.ne']
    rfl
  rw [eq,← mul_div_assoc,div_le_iff₀ good,mul_comm (q y)]
  exact mul_le_mul_of_nonneg_right (dec y) (q0 y)

def transition [MeasurableEq X] [MeasurableConstSMul G X] (hq : Good q)
    (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ x, 0 ≤ q x) (dec : ∀ x, total R p x ≤ total R q x) :
    Flow S p q where
  a := ratio R q
  good := by
    have t := (total_good R q hq).comp (measurable_fst (β := X))
    exact Good.branch R.borel (Good.branch (t.meas.eq measurable_const).setOf
      (Good.branch (measurable_fst.eq measurable_snd).setOf Good.one Good.zero)
      ((hq.comp measurable_snd).div t)) Good.zero
  nn := ratio_nonneg R q q0
  supp x y e := Finset.mem_image.mpr (R.moves x y (by
    by_contra no
    simp [ratio,no] at e))
  row := ratio_row R q
  col := ratio_col R p q p0 q0 dec

end Accounting
end SparseErrors
