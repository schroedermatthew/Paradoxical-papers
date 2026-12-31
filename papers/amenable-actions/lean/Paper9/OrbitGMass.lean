import Paper9.OrbitGGraphs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.Arithmetic

/-! The mass-transport step of Proposition 31. Partition by the
finite class size and count the selected Borel graphs in each direction. -/

open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Paper9.OrbitG

variable {I X : Type} [MetricSpace X] {R : X → X → Prop} [MeasurableSpace X]

def stratum (R : X → X → Prop) (k : ℕ) := {x | {y | R x y}.ncard = k}

omit [MetricSpace X] [MeasurableSpace X] in
theorem same_size (eq : Equivalence R) {x y} (r : R x y) {k}
    (hx : x ∈ stratum R k) : y ∈ stratum R k := by
  have e : {z | R x z} = {z | R y z} :=
    Set.ext fun _ => ⟨fun h => eq.trans (eq.symm r) h,fun h => eq.trans r h⟩
  change {z | R y z}.ncard = k
  rw [← e]
  exact hx

namespace Graphs
variable (L : Graphs R I) {μ : Measure X}

theorem count_eq (V : I → Set X) (x : X) :
    (L.count V x : ℝ≥0∞) = ∑ i ∈ L.J, (V i).indicator (1 : X → ℝ≥0∞) x := by
  simp only [indicator,Pi.one_apply,Finset.sum_boole,count]

include L in
theorem meas_stratum (k : ℕ) : MeasurableSet (stratum R k) := by
  let V (i) := L.out univ i
  have e : stratum R k = {x | (∑ i ∈ L.J, (V i).indicator (1 : X → ℝ≥0∞) x) = k} := by
    ext x
    simp only [stratum,mem_ofPred_eq,← L.count_eq,L.out_count univ (mem_univ x),V,Nat.cast_inj]
  rw [e]
  exact measurableSet_eq_fun (L.J.measurable_sum
    (f := fun i => (V i).indicator (1 : X → ℝ≥0∞))
    (fun i _ => measurable_one.indicator ((L.meas i).inter MeasurableSet.univ))) measurable_const

theorem total (V : I → Set X) (m : ∀ i, MeasurableSet (V i)) :
    (∫⁻ x, (L.count V x : ℝ≥0∞) ∂μ) = ∑ i ∈ L.J, μ (V i) := by
  simp_rw [L.count_eq]
  rw [lintegral_finsetSum _ (f := fun i => (V i).indicator (1 : X → ℝ≥0∞))
    (fun i _ => measurable_one.indicator (m i))]
  exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (m i)

variable [BorelSpace X]

theorem balance (inv : Absorb.Invariant R μ) {A : Set X} (ma : MeasurableSet A) :
    (∫⁻ x, (L.count (L.out A) x : ℝ≥0∞) ∂μ) =
    (∫⁻ y, (L.count (L.into A) y : ℝ≥0∞) ∂μ) := by
  have m (i) : MeasurableSet (L.out A i) := (L.meas i).inter ma
  have mi (i) : MeasurableSet (L.into A i) :=
    (L.f i).measurableEmbedding.measurableSet_image' (m i)
  rw [L.total _ m,L.total _ mi]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold into
  rw [image_eq_range]
  exact (inv (L.out A i) (m i) _ ((L.f i).continuous.measurable.comp measurable_subtypeVal)
    ((L.f i).injective.comp Subtype.val_injective) (fun z => L.mov _ _ z.2.1)).symm

include L in
theorem part (eq : Equivalence R) (fin : ∀ x, {y | R x y}.Finite)
    (inv : Absorb.Invariant R μ) {A : Set X} (ma : MeasurableSet A)
    {n : ℕ} (small : ∀ x, n * {y | R y x ∧ y ∈ A}.ncard ≤ {y | R x y}.ncard)
    (k : ℕ) : n * μ (A ∩ stratum R k) ≤ μ (stratum R k) := by
  by_cases h : k = 0
  · have e : stratum R k = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      (ncard_pos (fin x)).mpr ⟨x,eq.refl x⟩ |>.ne ((show {z | R x z}.ncard = k from hx).trans h).symm
    simp [e]
  let B := A ∩ stratum R k
  have mb : MeasurableSet B := ma.inter (L.meas_stratum k)
  have source (x) : (L.count (L.out B) x : ℝ≥0∞) = (k : ℝ≥0∞) * B.indicator 1 x := by
    by_cases hx : x ∈ B
    · rw [L.out_count B hx,indicator_of_mem hx,Pi.one_apply,mul_one]
      exact congrArg Nat.cast hx.2
    · have empty : L.J.filter (fun i => x ∈ L.out B i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ e => hx e.2
      simp [count,empty,indicator_of_notMem hx]
  have target (x) : (n : ℝ≥0∞) * L.count (L.into B) x ≤
      (k : ℝ≥0∞) * (stratum R k).indicator 1 x := by
    rw [L.into_count,← Nat.cast_mul]
    by_cases hx : x ∈ stratum R k
    · have sub : {y | R y x ∧ y ∈ B} ⊆ {y | R y x ∧ y ∈ A} := fun _ a => ⟨a.1,a.2.1⟩
      have f : {y | R y x ∧ y ∈ A}.Finite := (fin x).subset fun _ h => eq.symm h.1
      rw [indicator_of_mem hx,Pi.one_apply,mul_one,Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (ncard_le_ncard sub f)).trans
        ((small x).trans (show {y | R x y}.ncard = k from hx).le)
    · have e : {y | R y x ∧ y ∈ B} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ a => hx (same_size eq a.1 a.2.2)
      simp [e]
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr h) (ENNReal.natCast_ne_top k)).mp
  have le := lintegral_mono (μ := μ) target
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),← L.balance inv mb] at le
  simp_rw [source] at le
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),lintegral_indicator_one mb,
    lintegral_indicator_one (L.meas_stratum k),mul_left_comm] at le
  exact le

include L in
theorem bound (eq : Equivalence R) (fin : ∀ x, {y | R x y}.Finite)
    (inv : Absorb.Invariant R μ) {A : Set X} (ma : MeasurableSet A)
    {n : ℕ} (small : ∀ x, n * {y | R y x ∧ y ∈ A}.ncard ≤ {y | R x y}.ncard) :
    n * μ A ≤ μ univ := by
  have pw : Pairwise (Function.onFun Disjoint (stratum R)) :=
    fun i j h => disjoint_left.mpr fun x a b => h
      ((show {y | R x y}.ncard = i from a).symm.trans b)
  have pair : Pairwise (Function.onFun Disjoint fun i => A ∩ stratum R i) :=
    fun _ _ h => (pw h).mono inter_subset_right inter_subset_right
  have all : ⋃ i, stratum R i = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨_,show {y | R x y}.ncard = _ from rfl⟩
  have a := measure_iUnion (μ := μ) pair (fun i => ma.inter (L.meas_stratum i))
  have b := measure_iUnion (μ := μ) pw L.meas_stratum
  rw [← inter_iUnion,all,inter_univ] at a
  rw [all] at b
  rw [a,b,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (L.part eq fin inv ma small)

end Graphs
end Paper9.OrbitG
