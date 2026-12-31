import Paper8.FiberSlice
import Paper8.FiberModels
import Paper8.TowerMass
import Mathlib.Tactic.Linarith

/-! §8.4. Comparison of masses for two possible competitors. Reuse
the estimates of §3 on a pair of subsets of the acting group. -/

open Set TopologicalSpace Paper8.Tower
open scoped Classical
namespace Paper8.Fiber.Selection
variable {H V I : Type} [MetricSpace V] [CompactSpace V]

theorem finite_capture (w : V → Weights H) (hc : Continuous w)
    (pos : ∀ x i, 0 ≤ w x i) (one : ∀ x, ∑' i, w x i = 1) :
    ∃ S : Finset H, ∀ x, 7/8 < ∑ i ∈ S, w x i := by
  let U (s : Finset H) := {x | 7/8 < ∑ i ∈ s, w x i}
  have op (s) : IsOpen (U s) := isOpen_lt continuous_const
    (continuous_finsetSum _ fun i _ =>
      (lp.evalCLM ℝ (fun _ : H => ℝ) 1 i).continuous.comp hc)
  have cov : univ ⊆ ⋃ s, U s := by
    intro x _
    have h : HasSum (fun i => w x i) 1 := one x ▸ (w x).memℓp.summable_of_one.hasSum
    exact mem_iUnion.mpr (h.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))).exists
  obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover U op cov
  refine ⟨T.biUnion id,fun x => ?_⟩
  obtain ⟨s,h,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_biUnion.mpr ⟨s,h,hi⟩) (fun _ _ _ => pos _ _))

theorem high [Group H] (S : Finset H) (g : H) (u v : Weights H)
    (pos : ∀ i, 0 ≤ u i) (big : 7/8 < ∑ i ∈ S, u i)
    (defect : (∑' i, |v (g*i) - u i|) < 1/8)
    {A B : Set H} (cov : ∀ i ∈ S, i ∈ A ∨ g*i ∈ B) : 3/4 < mass A u + mass B v := by
  let D := (fun i => g*i) ⁻¹' B
  have dif := (abs_lt.mp ((move_estimate D B g u v (fun _ => Iff.rfl)).trans_lt defect)).1
  have est : ∑ i ∈ S, u i ≤ mass A u + mass D u := by
    refine le_trans (b := ∑ i ∈ S, (A.indicator u + D.indicator u) i) ?_
      (sum_le_hasSum _ ?_ (((u.memℓp.summable_of_one.indicator A).hasSum).add
        (u.memℓp.summable_of_one.indicator D).hasSum))
    swap
    · intro i _
      exact add_nonneg (indicator_nonneg (fun i _ => pos i) i)
        (indicator_nonneg (fun i _ => pos i) i)
    · apply Finset.sum_le_sum
      intro i hi
      simp only [Pi.add_apply]
      rcases cov i hi with h|h
      · rw [indicator_of_mem h]
        exact le_add_of_nonneg_right (indicator_nonneg (fun i _ => pos i) i)
      · rw [indicator_of_mem (show i ∈ D from h)]
        exact le_add_of_nonneg_left (indicator_nonneg (fun i _ => pos i) i)
  linarith

theorem clopen_pick [ZeroDimensionalSpace V] (U : I → Set V)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ f : V → I, IsLocallyConstant f ∧ ∀ x, x ∈ U (f x) := by
  obtain ⟨n,W,b,hw,cw,sep,sub⟩ := clopen_refinement U op cov
  choose a ha using cw
  have lc : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun x => ((hw _).2.eventually_mem (ha x)).mono fun y h => sep _ _ y (ha y) h
  exact ⟨b ∘ a,lc.comp b,fun x => sub _ (ha x)⟩

theorem low {w : V → Weights H} (hw : Continuous w)
    [ZeroDimensionalSpace V] (pos : ∀ x i, 0 ≤ w x i) (one : ∀ x, ∑' i, w x i = 1)
    {A : V → Port → Set H} (hl : ∀ i, IsLocallyConstant fun v => A v i)
    (sep : ∀ x i j h, h ∈ A x i → h ∈ A x j → i = j) :
    ∃ f : V → Port, IsLocallyConstant f ∧ ∀ x, mass (A x (f x)) (w x) < 3/8 := by
  apply clopen_pick (fun i => {x | mass (A x i) (w x) < 3/8})
  · intro i
    apply isOpen_lt _ continuous_const
    rw [continuous_iff_continuousAt]
    intro x
    apply ((continuous_mass (A x i)).comp hw).continuousAt.congr
    exact ((hl i).eventually_eq x).mono fun y hy =>
      congrArg (fun a => mass a (w y)) hy.symm
  · intro x
    change ∃ i, mass (A x i) (w x) < 3/8
    by_contra! bad
    have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bad i)).trans
      (sum_mass_le_one (w x) (pos x) (one x) (A x) (sep x))
    norm_num [Port] at h

end Paper8.Fiber.Selection
