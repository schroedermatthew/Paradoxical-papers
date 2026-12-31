import Paper9.WorldFull

/-! Pairwise disjoint translates of a fixed-point set. No independence
theorem is needed, even for a shift of finite order. -/
open Set MeasureTheory
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase

def FreeAE (H Y : Type) [Group H] [MulAction H Y] [MeasurableSpace Y] :=
  ∀ μ : Measure Y, IsProbabilityMeasure μ → SMulInvariantMeasure H Y μ →
    ∀ a : H, a ≠ 1 → μ {x | a • x = x} = 0

variable {G K : Type} [Group G] [Group K]

def flip (v : K) (i : Site G) : Lamp G K :=
  ⟨1,fun j => if j = i then v else 1,
    (finite_singleton i).subset (by intro j h; by_contra e; exact h (ite_eq_right e))⟩

lemma change (v : K) (x : Space G K) (i j : Site G) :
    (flip v i • x) j = (if j = i then v else 1) * x j := by simp [Lamp.act,flip]

lemma distinct {a : Lamp G K} (h : a.move ≠ 1) {v : K} (hv : v ≠ 1) :
    Pairwise (Function.onFun Disjoint (fun n : ℕ =>
      (flip v ((1 : G),n,0) • ·) ⁻¹' {x : Space G K | a • x = x})) := by
  intro n m ne
  apply disjoint_left.mpr
  intro x u w
  let j : Site G := (1,n,0)
  let k : Site G := (1,m,0)
  have e (i : Site G) (hi : a • (flip v i • x) = flip v i • x) :
      (flip v i • x) (go a.move j) = a.mask j * (flip v i • x) j :=
    (congrFun hi _).symm.trans (Lamp.at_source a _ _)
  have r := e j u
  have s := e k w
  have z : ∀ t, go a.move j ≠ ((1 : G),t,0) := by simp [j,go,h]
  have d : j ≠ k := by simp [j,k,ne]
  rw [change,change,ite_eq_right (z n),ite_eq_left rfl,one_mul] at r
  rw [change,change,ite_eq_right (z m),ite_eq_right d,one_mul,one_mul] at s
  exact hv (mul_right_cancel (show v * x j = 1 * x j by rw [one_mul]; exact mul_left_cancel (r.symm.trans s)))

variable [TopologicalSpace K] [DiscreteTopology K] [Nontrivial K]
    [MeasurableSpace (Space G K)] [BorelSpace (Space G K)]

theorem free : FreeAE (Lamp G K) (Space G K) := by
  intro μ prob inv a h
  by_cases g : a.move = 1
  · have emp : {x : Space G K | a • x = x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x e
      apply h
      refine Lamp.ext g (funext fun u => ?_)
      have z := congrFun (show a • x = x from e) u
      simp [Lamp.act,g] at z
      exact z
    rw [emp,measure_empty]
  obtain ⟨v,hv⟩ := exists_ne (1 : K)
  let S := {x : Space G K | a • x = x}
  have s : MeasurableSet S := (isClosed_eq (continuous_const_smul a) continuous_id).measurableSet
  let f (n : ℕ) : Lamp G K := flip v (1,n,0)
  let U (n : ℕ) := (f n • ·) ⁻¹' S
  have m (n) : MeasurableSet (U n) := (continuous_const_smul (f n)).measurable s
  have q (n) : μ (U n) = μ S := SMulInvariantMeasure.measure_preimage_smul (f n) s
  by_contra bad
  apply measure_ne_top μ (⋃ n, U n)
  rw [measure_iUnion (distinct g hv) m]
  exact (tsum_congr q).trans (ENNReal.tsum_const_eq_top_of_ne_zero bad)

end Paper9.UniversalCase
