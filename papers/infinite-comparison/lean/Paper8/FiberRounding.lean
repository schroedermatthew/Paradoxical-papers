import Paper8.FiberSeparation
import Paper8.FiberWeights

/-! §8.6. Clear the error of a real sum of coboundaries by scaling
once, then round every coefficient function to a nonnegative clopen
height. The additive constants disappear in the differences. -/

open Set TopologicalSpace
namespace Paper8.Fiber
variable {Z H : Type} [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
    [Group H] [MulAction H Z] [ContinuousConstSMul H Z]

private lemma round_height (f : C(Z,ℝ)) :
    ∃ h : Z → ℕ, IsLocallyConstant h ∧
      ∀ x y, f x - f y - 2 ≤ (h x : ℝ) - h y := by
  obtain ⟨c,hc⟩ := (isCompact_range f.continuous).bddBelow
  let U (n : ℕ) := {z | |(n : ℝ) - (f z - c)| < 1}
  have op (n : ℕ) : IsOpen (U n) := isOpen_lt
    (continuous_const.sub (f.continuous.sub continuous_const)).abs continuous_const
  have cov (z : Z) : ∃ n, z ∈ U n := by
    have le : c ≤ f z := hc (mem_range_self z)
    refine ⟨⌊f z - c⌋₊,?_⟩
    change |(⌊f z - c⌋₊ : ℝ) - (f z - c)| < 1
    rw [abs_lt]
    constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr le),Nat.lt_floor_add_one (f z - c)]
  obtain ⟨h,hl,ok⟩ := Selection.clopen_pick U op cov
  refine ⟨h,hl,fun x y => ?_⟩
  change ∀ z, |(h z : ℝ) - (f z - c)| < 1 at ok
  linarith [(abs_lt.mp (ok x)).1,(abs_lt.mp (ok y)).2]

theorem surplus [MeasurableSpace Z] [BorelSpace Z] (hn : NoInvariantProbability H Z) :
    ∃ (n : ℕ) (g : Fin n → H) (h : Fin n → Z → ℕ),
      (∀ i, IsLocallyConstant (h i)) ∧
      ∀ x, ∑ i, h i ((g i)⁻¹ • x) < ∑ i, h i x := by
  obtain ⟨w,hw,positive⟩ := positive_difference hn
  obtain ⟨n,t,u,e⟩ := Submodule.mem_span_set'.mp hw
  have diff (i : Fin n) : ∃ g : H, ∃ f : C(Z,ℝ), (u i).val = f - shifted g f :=
    (u i).property
  choose g f hf using diff
  let r := 4 * (n : ℝ) + 2
  let F (i : Fin n) := (r * t i) • f i
  choose h localH bound using fun i => round_height (F i)
  refine ⟨n,g,h,localH,fun x => ?_⟩
  have ident : ∑ i, (F i x - F i ((g i)⁻¹ • x)) = r * w x := by
    rw [← e,sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf i]
    change r * t i * f i x - r * t i * f i _ = r * (t i * (f i x - f i _))
    rw [← mul_sub,mul_assoc]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => bound i x ((g i)⁻¹ • x))
  rw [Finset.sum_sub_distrib,ident,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_sub_distrib] at hsum
  have hh : (∑ i, (h i ((g i)⁻¹ • x) : ℝ)) < ∑ i, (h i x : ℝ) := by
    have hp : 0 < r := by unfold r; positivity
    have h' := mul_lt_mul_of_pos_left (positive x) hp
    unfold r at *
    linarith
  exact_mod_cast hh

end Paper8.Fiber
