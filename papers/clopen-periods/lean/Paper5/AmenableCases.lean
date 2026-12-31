import Paper1.Tarski
import Paper5.ChargeAuxiliary
import Paper5.Corollaries
import Paper5.ChargeAmenable

/-!
# Invariant probabilities and amenability (§§1.3 and 2.3)

An invariant mean supplies a probability for every compact Hausdorff
action. In the other direction, average the probabilities in a
topologically amenable action and take a pointwise ultrafilter limit
on subsets of the group.
-/

noncomputable section
namespace Paper5
open Classical TopologicalSpace MeasureTheory Filter Topology

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CompactSpace X] [T2Space X]

namespace AmenableCases

theorem compact_boolean [Nonempty X] [ZeroDimensionalSpace X]
    (ha : Paper1.IsAmenable Γ) : HasInvariantProbability Γ X := by
  obtain ⟨μ,hm,hi⟩ := ha.hasInvariantProb (X := X)
  let c : ClopenCharge Γ X ℝ := {
    val := fun U => μ U
    unit := hm.univ
    add := fun U V h => hm.add _ trivial _ trivial (Clopens.coe_disjoint.mpr h)
    inv := fun g U => by
      have e : (g • ·) ⁻¹' (U : Set X) = (g⁻¹ • ·) '' (U : Set X) := by
        ext x
        exact ⟨fun h => ⟨g • x,h,inv_smul_smul _ _⟩,
          by rintro ⟨y,hy,rfl⟩; simpa using hy⟩
      change μ ((g • ·) ⁻¹' (U : Set X)) = μ U
      rw [e,hi _ _ trivial] }
  by_contra no
  obtain ⟨f,hf,hp⟩ := positive_of_no_probability no
  have hn : 0 ≤ c.toCharge.val (f - 1) := by
    rw [ClopenCharge.formula]
    apply Finset.sum_nonneg
    intro i hi'
    obtain ⟨x,rfl⟩ := ClopenCharge.mem_values.mp hi'
    have hx : 0 ≤ (f - 1) x := sub_nonneg.mpr (hp x)
    rw [zsmul_eq_mul]
    exact mul_nonneg (Int.cast_nonneg hx) (hm.nonneg _ trivial)
  have he : c.toCharge.val f = 0 := c.toCharge.differences_le_ker hf
  rw [map_sub,he,c.toCharge.unit] at hn
  norm_num at hn

end AmenableCases

/-- Extend the orbit of a single point to the compact space of
ultrafilters, then transport its invariant probability back to X. -/
theorem invariant_probability_of_amenable [Nonempty X] (ha : Paper1.IsAmenable Γ) :
    HasInvariantProbability Γ X := by
  let _ : MulAction Γ (Ultrafilter Γ) := {
    smul := fun g u => Ultrafilter.map (g * ·) u
    one_smul := fun u => by
      change Ultrafilter.map ((1 : Γ) * ·) u = u
      rw [show ((1 : Γ) * ·) = id from funext one_mul,Ultrafilter.map_id]
    mul_smul := fun g h u => by
      change Ultrafilter.map ((g*h) * ·) u = Ultrafilter.map (g * ·) (Ultrafilter.map (h * ·) u)
      rw [Ultrafilter.map_map]; simp [Function.comp_def,mul_assoc] }
  let _ : ContinuousConstSMul Γ (Ultrafilter Γ) := by
    constructor
    intro g
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨s,rfl⟩
    exact ultrafilter_isOpen_basic ((g * ·) ⁻¹' s)
  let x : X := Classical.arbitrary _
  let p : C(Ultrafilter Γ,X) := ⟨Ultrafilter.extend (· • x),continuous_ultrafilter_extend _⟩
  apply (AmenableCases.compact_boolean (X := Ultrafilter Γ) ha).push p
  intro g
  have e : (fun u => p (g • u)) = fun u => g • p u := by
    apply denseRange_pure.equalizer (p.continuous.comp (continuous_const_smul g))
      ((continuous_const_smul g).comp p.continuous)
    funext a
    change Ultrafilter.extend (· • x) (Ultrafilter.map (g * ·) (pure a)) =
      g • Ultrafilter.extend (· • x) (pure a)
    rw [Ultrafilter.map_pure,ultrafilter_extend_pure,ultrafilter_extend_pure,mul_smul]
  exact congrFun e

theorem infinite_period_of_amenable [Nonempty X] (ha : Paper1.IsAmenable Γ) :
    period Γ X = 0 :=
  (invariant_probability_of_amenable ha).infinite

namespace AmenableCases

def mass (A : Set Γ) (p : LOne Γ) := ∑' u, A.indicator (fun t => p t) u

omit [Group Γ] in
theorem mass_summable (A : Set Γ) (p : LOne Γ) :
    Summable (A.indicator fun t => p t) :=
  (LOne.hasSum_norm p).summable.of_norm.indicator A

omit [Group Γ] in
theorem mass_sub (A : Set Γ) (p q : LOne Γ) :
    ‖mass A p - mass A q‖ ≤ ‖p-q‖ := by
  unfold mass
  rw [← (mass_summable A p).tsum_sub (mass_summable A q)]
  have h := (mass_summable A p).sub (mass_summable A q)
  refine (norm_tsum_le_tsum_norm h.norm).trans ?_
  rw [← (LOne.hasSum_norm (p-q)).tsum_eq]
  refine h.norm.tsum_le_tsum (fun i => ?_) (LOne.hasSum_norm _).summable
  by_cases e : i ∈ A
  · simp [e]
  · simp [e]

omit [Group Γ] in
theorem continuous_mass (A : Set Γ) : Continuous (mass A) := by
  suffices LipschitzWith 1 (mass A) from this.continuous
  exact lipschitzWith_iff_norm_sub_le.mpr (fun p q => by simpa using mass_sub A p q)

theorem mass_move (A : Set Γ) (g : Γ) (p : LOne Γ) :
    mass ((g * ·) '' A) (LOne.move g p) = mass A p := by
  unfold mass
  rw [← (Equiv.mulLeft g).tsum_eq]
  refine tsum_congr fun i => ?_
  simp [Set.indicator,LOne.move_apply]


omit [T2Space X] in
theorem approximate (ha : TopologicallyAmenable Γ X) (hp : HasInvariantProbability Γ X)
    (F : Finset Γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Set Γ → ℝ, Paper1.IsFinAddProb Set.univ a ∧
      ∀ g ∈ F, ∀ A, |a ((g * ·) '' A) - a A| ≤ ε := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,hm,hi⟩ := hp
  obtain ⟨p,hp,he⟩ := ha F ε hε
  let w (A : Set Γ) (x : X) := mass A (p x)
  have c (A) : Continuous (w A) := (continuous_mass _).comp p.continuous
  have it (A) : Integrable (w A) μ :=
    (c A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun A => ∫ x, w A x ∂μ,⟨?_,?_,?_⟩,?_⟩
  · intro A _
    apply integral_nonneg
    intro x
    exact tsum_nonneg (Set.indicator_nonneg fun i _ => (hp x).1 i)
  · have e (x) : w Set.univ x = 1 := by
      simpa [w,mass] using ((LOne.prob_iff _).mp (hp x)).2.tsum_eq
    simp [e]
  · intro A _ B _ d
    have e (x) : w (A ∪ B) x = w A x + w B x := by
      unfold w mass
      rw [Set.indicator_union_of_disjoint d,(mass_summable A _).tsum_add (mass_summable B _)]
    simp_rw [e]
    exact integral_add (it A) (it B)
  · intro g hg A
    let B := (g * ·) '' A
    have mg := (continuous_const_smul (T := X) g).measurable
    have eq : μ.map (g • ·) = μ :=
      Measure.ext fun U hU => (Measure.map_apply mg hU).trans (hi g U hU)
    have iv : (∫ x, w B (g • x) ∂μ) = ∫ x, w B x ∂μ := by
      rw [← integral_map mg.aemeasurable (c B).aestronglyMeasurable,eq]
    have ig : Integrable (fun x => w B (g • x)) μ :=
      ((c B).comp (continuous_const_smul g)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change |(∫ x, w B x ∂μ) - ∫ x, w A x ∂μ| ≤ ε
    rw [← iv,← integral_sub ig (it A),← Real.norm_eq_abs]
    have near (x) : ‖w B (g • x) - w A x‖ ≤ ε := by
      unfold w
      rw [← mass_move A g (p x)]
      exact (mass_sub B _ _).trans (he g hg x).le
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => w B (g • x) - w A x) (Eventually.of_forall near)

end AmenableCases

omit [T2Space X] in
theorem TopologicallyAmenable.amenable_of_probability
    (ha : TopologicallyAmenable Γ X) (hp : HasInvariantProbability Γ X) :
    Paper1.IsAmenable Γ := by
  let U := Ultrafilter.of (atTop : Filter (Finset Γ × ℕ))
  have hu : (U : Filter (Finset Γ × ℕ)) ≤ atTop := Ultrafilter.of_le _
  choose a h e using fun i : Finset Γ × ℕ =>
    AmenableCases.approximate ha hp i.1 (1/(i.2+1 : ℝ)) (by positivity)
  have lim (A : Set Γ) : ∃ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun i => a i A) U (𝓝 t) := by
    have b (i) : a i A ∈ Set.Icc (0 : ℝ) 1 := by
      have sum := (h i).add A trivial Aᶜ trivial disjoint_compl_right
      rw [Set.union_compl_self,(h i).univ] at sum
      exact ⟨(h i).nonneg A trivial,by linarith [(h i).nonneg Aᶜ trivial]⟩
    exact isCompact_Icc.ultrafilter_le_nhds (U.map (fun i => a i A))
      (le_principal_iff.mpr (mem_map.mpr (univ_mem' b)))
  choose m bound conv using lim
  refine ⟨m,⟨fun A _ => (bound A).1,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique (conv _) (by simp only [(h _).univ]; exact tendsto_const_nhds)
  · intro A _ B _ d
    have ab : (fun i => a i (A ∪ B)) = fun i => a i A + a i B :=
      funext fun i => (h i).add _ trivial _ trivial d
    exact tendsto_nhds_unique (conv _) (by rw [ab]; exact (conv A).add (conv B))
  · intro g A _
    let B := (g * ·) '' A
    have low : Tendsto (fun i : Finset Γ × ℕ => 1/(i.2+1 : ℝ)) U (𝓝 0) := by
      apply Tendsto.mono_left _ hu
      rw [← Filter.prod_atTop_atTop_eq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd
    have diff : Tendsto (fun i => |a i B - a i A|) U (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ low
      filter_upwards [hu (eventually_ge_atTop (({g},0) : Finset Γ × ℕ))] with i hi
      exact e i g (hi.1 (Finset.mem_singleton_self _)) A
    exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique ((conv B).sub (conv A)).abs diff))

omit [T2Space X] in
theorem TopologicallyAmenable.no_probability (ha : TopologicallyAmenable Γ X)
    (hg : ¬Paper1.IsAmenable Γ) : ¬HasInvariantProbability Γ X :=
  fun hp => hg (ha.amenable_of_probability hp)

end Paper5
