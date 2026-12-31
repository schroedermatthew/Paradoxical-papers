import Paper8.FiberSeparation

/-! §7.2. The sum on each fiber intertwines the two actions. Its
integral against an invariant probability on the factor would
annihilate a strictly positive coboundary sum upstairs. -/

open Set MeasureTheory
namespace Paper8
variable {G Q X Y : Type} [Group G] [Group Q]
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MulAction G X] [MulAction Q Y] [ContinuousConstSMul G X] [ContinuousConstSMul Q Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- §7.2. Continuous fiber sums suffice even if no common size is given. -/
theorem noInvariant_of_continuous_fiber_sums (π : G →* Q) {ρ : X → Y}
    (hs : Function.Surjective ρ) (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x)
    (fib : Y → Finset X) (mem : ∀ y x, x ∈ fib y ↔ ρ x = y)
    (cts : ∀ f : C(X,ℝ), Continuous fun y => ∑ x ∈ fib y, f x)
    (hn : NoInvariantProbability G X) : NoInvariantProbability Q Y := by
  rintro ⟨μ,prob,inv⟩
  let A (f : C(X,ℝ)) (y : Y) := ∑ x ∈ fib y, f x
  have hA (f) : Integrable (A f) μ :=
    (cts f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eqv (g : G) (f : C(X,ℝ)) (y : Y) :
      A (Fiber.shifted g f) y = A f ((π g)⁻¹ • y) := by
    apply Finset.sum_nbij (fun x => g⁻¹ • x)
    · intro x hx
      rw [mem,he,map_inv,(mem _ _).mp hx]
    · exact (MulAction.injective _).injOn
    · intro z hz
      exact ⟨g • z, (mem _ _).mpr (by rw [he,(mem _ _).mp hz,smul_inv_smul]),
        inv_smul_smul _ _⟩
    · intro x _
      rfl
  have zero (w : C(X,ℝ)) (hw : w ∈ Submodule.span ℝ (Fiber.differences G X)) :
      ∫ y, A w y ∂μ = 0 := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g,f,rfl⟩ := hw
      have e : A (f-Fiber.shifted g f) = fun y => A f y - A (Fiber.shifted g f) y := by
        funext y
        simp only [A,sub_apply,Finset.sum_sub_distrib]
      rw [e,integral_sub (hA f) (hA _)]
      apply sub_eq_zero.mpr
      simp_rw [eqv]
      exact ((measurePreserving_smul ((π g)⁻¹) μ).integral_comp
        (Homeomorph.smul (α := Y) ((π g)⁻¹)).measurableEmbedding (A f)).symm
    | zero => simp [A]
    | add f g _ _ ih1 ih2 =>
      have e : A (f+g) = fun y => A f y + A g y := by
        funext y
        simp only [A,add_apply,Finset.sum_add_distrib]
      rw [e,integral_add (hA _) (hA _),ih1,ih2,add_zero]
    | smul c f _ ih =>
      have e : A (c • f) = fun y => c * A f y := by
        funext y
        simp only [A,smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [e,integral_const_mul,ih,mul_zero]
  obtain ⟨w,hw,hpos⟩ := Fiber.positive_difference hn
  have lb (y : Y) : (1:ℝ)/2 ≤ A w y := by
    obtain ⟨x,hx⟩ := hs y
    exact (hpos x).le.trans (Finset.single_le_sum (f := w)
      (fun z _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (hpos z).le) ((mem _ _).mpr hx))
  have bound := integral_mono (integrable_const ((1:ℝ)/2)) (hA w) lb
  rw [zero w hw] at bound
  norm_num [integral_const] at bound

end Paper8
