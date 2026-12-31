import Paper9.OrbitGMass

/-! Transfer a comparison of counts on every fiber to a
comparison of measures, allowing a fixed integer multiplicity. -/

open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Paper9.OrbitG.Graphs
variable {I X : Type} [MetricSpace X] {R : X → X → Prop} [MeasurableSpace X]
  [BorelSpace X] (L : Graphs R I) {μ : Measure X}

theorem portion (inv : Absorb.Invariant R μ) {A : Set X} (ma : MeasurableSet A)
    (k : ℕ) : (∫⁻ x, (L.count (L.into (A ∩ stratum R k)) x : ℝ≥0∞) ∂μ) =
      k * μ (A ∩ stratum R k) := by
  let B := A ∩ stratum R k
  have mb : MeasurableSet B := ma.inter (L.meas_stratum k)
  have source (x) : (L.count (L.out B) x : ℝ≥0∞) = (k : ℝ≥0∞) * B.indicator 1 x := by
    by_cases hx : x ∈ B
    · rw [L.out_count B hx,indicator_of_mem hx,Pi.one_apply,mul_one]
      exact congrArg Nat.cast hx.2
    · have empty : L.J.filter (fun i => x ∈ L.out B i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ e => hx e.2
      simp [count,empty,indicator_of_notMem hx]

  rw [← L.balance inv mb]
  simp_rw [source]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),lintegral_indicator_one mb]

include L in
theorem ratio (eq : Equivalence R) (fin : ∀ x, {y | R x y}.Finite)
    (inv : Absorb.Invariant R μ) {A B : Set X} (ma : MeasurableSet A) (mb : MeasurableSet B)
    {n : ℕ} (small : ∀ x, ({y | R x y} ∩ A).ncard ≤ n * ({y | R x y} ∩ B).ncard) :
    μ A ≤ n * μ B := by
  have part (k : ℕ) : μ (A ∩ stratum R k) ≤ n * μ (B ∩ stratum R k) := by
    by_cases h : k = 0
    · have e : stratum R k = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (ncard_pos (fin x)).mpr ⟨x,eq.refl x⟩ |>.ne ((show {z | R x z}.ncard = k from hx).trans h).symm
      simp [e]
    have point (x) : (L.count (L.into (A ∩ stratum R k)) x : ℝ≥0∞) ≤
        (n : ℝ≥0∞) * L.count (L.into (B ∩ stratum R k)) x := by
      rw [L.into_count,L.into_count,← Nat.cast_mul,Nat.cast_le]
      by_cases hx : x ∈ stratum R k
      · have same (U : Set X) : {y | R y x ∧ y ∈ U ∩ stratum R k} = {y | R x y} ∩ U :=
          Set.ext fun _ => ⟨fun r => ⟨eq.symm r.1,r.2.1⟩,
            fun r => ⟨eq.symm r.1,r.2,same_size eq r.1 hx⟩⟩
        rw [same,same]; exact small x
      · have e : {y | R y x ∧ y ∈ A ∩ stratum R k} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ a => hx (same_size eq a.1 a.2.2)
        rw [e,ncard_empty]; exact Nat.zero_le _
    have le := lintegral_mono (μ := μ) point
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      L.portion inv ma,L.portion inv mb,mul_left_comm (n : ℝ≥0∞)] at le
    exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr h) (ENNReal.natCast_ne_top k)).mp le
  have pw : Pairwise (Function.onFun Disjoint (stratum R)) :=
    fun i j h => disjoint_left.mpr fun x a b => h
      ((show {y | R x y}.ncard = i from a).symm.trans b)
  have sum (U : Set X) (m : MeasurableSet U) : μ U = ∑' i, μ (U ∩ stratum R i) := by
    have pair : Pairwise (Function.onFun Disjoint fun i => U ∩ stratum R i) :=
      fun _ _ h => (pw h).mono inter_subset_right inter_subset_right
    have all : ⋃ i, stratum R i = univ := eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨_,show {y | R x y}.ncard = _ from rfl⟩
    have a := measure_iUnion (μ := μ) pair (fun i => m.inter (L.meas_stratum i))
    rwa [← inter_iUnion,all,inter_univ] at a
  rw [sum _ ma,sum _ mb,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum part

end Paper9.OrbitG.Graphs
