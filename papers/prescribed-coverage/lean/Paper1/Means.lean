import Paper1.Tarski
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Paper 1: invariant means and the Stone–Čech compactification (Section 8.3)

`corollary83` is Corollary 8.3, `corollary83_free` its last sentence, and `invariantMean_iff_amenable`
the statement on countable groups after its proof.
-/

namespace Paper1

open Topology BoundedContinuousFunction MeasureTheory CompactlySupported
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-! ### A mean on all bounded functions -/

/-- A bounded real function. -/
def IsBdd (φ : X → ℝ) : Prop := ∃ C, ∀ x, |φ x| ≤ C

/-- **An invariant mean on all bounded functions**, if the finite sets do not expand: a limit of the averages over
the sets `F_{K,n}` from the proof of Theorem 8.1. For a function with `|φ| ≤ C` the sums of `φ ∘ g` and `φ` over `F`
differ by at most `C` times the numbers of points in `g • F \ F` and in `F \ g • F` together. -/
theorem exists_mean [DecidableEq X]
    (h : ¬∃ (S : Finset Γ) (ε : ℝ), 0 < ε ∧
      ∀ F : Finset X, (1 + ε) * (F.card : ℝ) ≤ (S • F).card) :
    ∃ M : (X → ℝ) → ℝ, M (fun _ => 1) = 1 ∧ (∀ φ, IsBdd φ → (∀ x, 0 ≤ φ x) → 0 ≤ M φ) ∧
      (∀ φ ψ, IsBdd φ → IsBdd ψ → M (fun x => φ x + ψ x) = M φ + M ψ) ∧
      (∀ (c : ℝ) φ, IsBdd φ → M (fun x => c * φ x) = c * M φ) ∧
      ∀ (g : Γ) φ, IsBdd φ → M (fun x => φ (g • x)) = M φ := by
  obtain ⟨𝒰, F, hF0, _, hF⟩ := exists_almost_invariant h
  let avg : (X → ℝ) → Finset Γ × ℕ → ℝ := fun φ i => (∑ x ∈ F i, φ x) / (F i).card
  have hlim : ∀ φ, IsBdd φ → ∃ L, Filter.Tendsto (avg φ) 𝒰 (𝓝 L) := by
    rintro φ ⟨C, hC⟩
    have h1 : ∀ i, avg φ i ∈ Set.Icc (-C) C := by
      intro i
      refine abs_le.1 ?_
      simp only [avg]
      rw [abs_div, abs_of_pos (hF0 i), div_le_iff₀ (hF0 i)]
      calc |∑ x ∈ F i, φ x| ≤ ∑ x ∈ F i, |φ x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ F i, C := Finset.sum_le_sum fun x _ => hC x
        _ = C * (F i).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map (avg φ))
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' h1)))
    exact ⟨L, hL⟩
  choose! M hM using hlim
  have hone : IsBdd fun _ : X => (1 : ℝ) := ⟨1, fun _ => by norm_num⟩
  have hadd : ∀ φ ψ : X → ℝ, IsBdd φ → IsBdd ψ → IsBdd fun x => φ x + ψ x := by
    rintro φ ψ ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  have hmul : ∀ (c : ℝ) (φ : X → ℝ), IsBdd φ → IsBdd fun x => c * φ x := by
    rintro c φ ⟨C, hC⟩
    exact ⟨|c| * C, fun x => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩
  refine ⟨M, ?_, fun φ hφ h0 => ?_, fun φ ψ hφ hψ => ?_,
    fun c φ hφ => ?_, fun g φ hφ => ?_⟩
  · refine tendsto_nhds_unique (hM _ hone) ?_
    have h2 : avg (fun _ => 1) = fun _ => 1 := by
      funext i
      simp only [avg, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_self (hF0 i).ne'
    rw [h2]
    exact tendsto_const_nhds
  · exact ge_of_tendsto' (hM φ hφ) fun i =>
      div_nonneg (Finset.sum_nonneg fun x _ => h0 x) (hF0 i).le
  · refine tendsto_nhds_unique (hM _ (hadd φ ψ hφ hψ)) ?_
    have h2 : avg (fun x => φ x + ψ x) = fun i => avg φ i + avg ψ i := by
      funext i
      simp only [avg]
      rw [Finset.sum_add_distrib, add_div]
    rw [h2]
    exact (hM φ hφ).add (hM ψ hψ)
  · refine tendsto_nhds_unique (hM _ (hmul c φ hφ)) ?_
    have h2 : avg (fun x => c * φ x) = fun i => c * avg φ i := by
      funext i
      simp only [avg]
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [h2]
    exact (hM φ hφ).const_mul c
  · obtain ⟨C, hC⟩ := hφ
    have hφ : IsBdd φ := ⟨C, hC⟩
    have hφg : IsBdd fun x => φ (g • x) := ⟨C, fun x => hC (g • x)⟩
    have h2 : Filter.Tendsto (fun i => avg (fun x => φ (g • x)) i - avg φ i) 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun i => 2 * C * ((((F i).image fun x => g • x) \ F i).card / (F i).card)) ?_ ?_
      · intro i
        have hinj : Function.Injective fun x : X => g • x := MulAction.injective g
        have h3 : ∑ x ∈ F i, φ (g • x) = ∑ y ∈ (F i).image fun x => g • x, φ y :=
          (Finset.sum_image fun x _ y _ hxy => hinj hxy).symm
        have h4 : (F i \ (F i).image fun x => g • x).card =
            (((F i).image fun x => g • x) \ F i).card :=
          Finset.card_sdiff_comm (Finset.card_image_of_injective _ hinj).symm
        have h5 : ∀ s : Finset X, |∑ x ∈ s, φ x| ≤ C * s.card := fun s =>
          calc |∑ x ∈ s, φ x| ≤ ∑ x ∈ s, |φ x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ s, C := Finset.sum_le_sum fun x _ => hC x
            _ = C * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have h6 := h5 (((F i).image fun x => g • x) \ F i)
        have h7 := h5 (F i \ (F i).image fun x => g • x)
        rw [h4] at h7
        simp only [avg]
        rw [h3, ← sub_div, ← Finset.sum_sdiff_sub_sum_sdiff, Real.norm_eq_abs, abs_div,
          abs_of_pos (hF0 i), div_le_iff₀ (hF0 i), mul_assoc, div_mul_cancel₀ _ (hF0 i).ne']
        exact (abs_sub _ _).trans (by linarith)
      · have h3 := (hF g).const_mul (2 * C)
        rwa [mul_zero] at h3
    have h3 := tendsto_nhds_unique ((hM _ hφg).sub (hM φ hφ)) h2
    linarith

/-! ### Means on bounded continuous functions, and measures on the compactification -/

section Topological

variable [TopologicalSpace X] [ContinuousConstSMul Γ X]

/-- The function `f ∘ g`, for a group element `g`. -/
def translate (g : Γ) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  f.compContinuous ⟨fun x => g • x, continuous_const_smul g⟩

variable (Γ X) in
/-- **There is an invariant mean on `C_b(X)`** (Section 8.3): a positive linear functional `M` with
`M 1 = 1` and `M (f ∘ g) = M f`. -/
def HasInvariantMean : Prop :=
  ∃ M : (X →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f, 0 ≤ f → 0 ≤ M f) ∧ M 1 = 1 ∧
    ∀ (g : Γ) f, M (translate g f) = M f

/-- The extension of a group element to the Stone–Čech compactification. -/
noncomputable def betaMap (g : Γ) : StoneCech X → StoneCech X :=
  stoneCechExtend (continuous_stoneCechUnit.comp (continuous_const_smul (T := X) g))

theorem betaMap_unit (g : Γ) (x : X) : betaMap g (stoneCechUnit x) = stoneCechUnit (g • x) :=
  stoneCechExtend_stoneCechUnit _ x

theorem continuous_betaMap (g : Γ) : Continuous (betaMap (X := X) g) :=
  continuous_stoneCechExtend _

/-- **The induced action on `βX`.** The laws hold by density. -/
noncomputable instance : MulAction Γ (StoneCech X) where
  smul g p := betaMap g p
  one_smul p := by
    have h : betaMap (X := X) (1 : Γ) = id :=
      stoneCech_hom_ext (continuous_betaMap 1) continuous_id (funext fun x => by
        rw [Function.comp_apply, betaMap_unit, one_smul]
        rfl)
    exact congrFun h p
  mul_smul g k p := by
    have h : betaMap (X := X) (g * k) = betaMap g ∘ betaMap k :=
      stoneCech_hom_ext (continuous_betaMap _) ((continuous_betaMap g).comp (continuous_betaMap k))
        (funext fun x => by
          simp only [Function.comp_apply, betaMap_unit, mul_smul])
    exact congrFun h p

theorem smul_unit (g : Γ) (x : X) : g • (stoneCechUnit x : StoneCech X) = stoneCechUnit (g • x) :=
  betaMap_unit g x

instance : ContinuousConstSMul Γ (StoneCech X) := ⟨continuous_betaMap⟩

noncomputable instance : MeasurableSpace (StoneCech X) := borel _

instance : BorelSpace (StoneCech X) := ⟨rfl⟩

variable (Γ X) in
/-- **There is an invariant regular Borel probability on `βX`** (Section 8.3). -/
def HasInvariantMeasure : Prop :=
  ∃ ν : Measure (StoneCech X), IsProbabilityMeasure ν ∧ ν.Regular ∧
    ∀ g : Γ, ν.map (fun p => g • p) = ν

/-- The restriction to `X` of a continuous function on `βX`. -/
noncomputable def restrictUnit (F : C(StoneCech X, ℝ)) : X →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact F).compContinuous
    ⟨stoneCechUnit, continuous_stoneCechUnit⟩

/-- **From 3 to 4**: the Riesz representation theorem on `βX`. -/
theorem HasInvariantMean.hasInvariantMeasure (h : HasInvariantMean Γ X) :
    HasInvariantMeasure Γ X := by
  obtain ⟨M, hpos, hone, hinv⟩ := h
  let Λ₀ : C_c(StoneCech X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => M (restrictUnit F.toContinuousMap)
      map_add' := fun F G => by
        rw [← map_add]
        rfl
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← map_smul]
        rfl }
  let Λ : C_c(StoneCech X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun F hF =>
    hpos _ fun x => hF (stoneCechUnit x)
  have hΛ : ∀ F : C_c(StoneCech X, ℝ),
      ∫ p, F p ∂(RealRMK.rieszMeasure Λ) = M (restrictUnit F.toContinuousMap) := fun F =>
    RealRMK.integral_rieszMeasure Λ F
  refine ⟨RealRMK.rieszMeasure Λ, ?_, inferInstance, fun g => ?_⟩
  · have h1 := hΛ (CompactlySupportedContinuousMap.continuousMapEquiv 1)
    have h2 : M (restrictUnit (CompactlySupportedContinuousMap.continuousMapEquiv
        (1 : C(StoneCech X, ℝ))).toContinuousMap) = 1 := by
      rw [← hone]
      rfl
    have h3 : ∫ p, (CompactlySupportedContinuousMap.continuousMapEquiv
        (1 : C(StoneCech X, ℝ))) p ∂(RealRMK.rieszMeasure Λ) =
        (RealRMK.rieszMeasure Λ).real Set.univ := by
      change ∫ _p, (1 : ℝ) ∂(RealRMK.rieszMeasure Λ) = _
      rw [integral_const, smul_eq_mul, mul_one]
    rw [h2, h3] at h1
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h1⟩
  · haveI : ((RealRMK.rieszMeasure Λ).map fun p => g • p).Regular :=
      Measure.Regular.map (Homeomorph.smul g)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F => ?_
    have hgc : Continuous fun p : StoneCech X => g • p := continuous_const_smul g
    have h0 : ∫ p, F p ∂((RealRMK.rieszMeasure Λ).map fun p => g • p) =
        ∫ p, F (g • p) ∂(RealRMK.rieszMeasure Λ) :=
      integral_map hgc.measurable.aemeasurable (map_continuous F).aestronglyMeasurable
    rw [h0, hΛ F]
    let G : C_c(StoneCech X, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
      (F.toContinuousMap.comp ⟨fun p => g • p, hgc⟩)
    have h1 := hΛ G
    have h2 : restrictUnit G.toContinuousMap = translate g (restrictUnit F.toContinuousMap) := by
      ext x
      change F (g • (stoneCechUnit x : StoneCech X)) = F (stoneCechUnit (g • x))
      rw [smul_unit]
    rw [h2, hinv] at h1
    exact h1

/-- **From 3 to 2**: the mean of the indicator of a clopen set, which is continuous. -/
theorem HasInvariantMean.hasInvariantProb (h : HasInvariantMean Γ X) :
    HasInvariantProb Γ {E : Set X | IsClopen E} := by
  classical
  obtain ⟨M, hpos, hone, hinv⟩ := h
  let μ : Set X → ℝ := fun E => if hE : IsClopen E then M (BoundedContinuousFunction.indicator E hE) else 0
  have hμ : ∀ E (hE : IsClopen E), μ E = M (BoundedContinuousFunction.indicator E hE) := fun E hE =>
    dif_pos hE
  refine ⟨μ, ⟨fun E hE => ?_, ?_, fun E hE F hF hEF => ?_⟩, fun g E hE => ?_⟩
  · rw [hμ E hE]
    exact hpos _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · rw [hμ _ isClopen_univ, ← hone]
    congr 1
    ext x
    exact Set.indicator_of_mem (Set.mem_univ x) _
  · rw [hμ _ (IsClopen.union hE hF), hμ E hE, hμ F hF, ← map_add]
    congr 1
    ext x
    exact congrFun (Set.indicator_union_of_disjoint hEF (1 : X → ℝ)) x
  · have hgE : IsClopen ((fun x => g • x) '' E) :=
      ⟨(Homeomorph.smul g).isClosedMap E hE.1, (Homeomorph.smul g).isOpenMap E hE.2⟩
    rw [hμ _ hgE, hμ E hE, ← hinv g]
    congr 1
    ext x
    change Set.indicator _ (1 : X → ℝ) (g • x) = Set.indicator E (1 : X → ℝ) x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem _ hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
      rintro ⟨y, hy, e⟩
      exact hx (smul_left_cancel g e ▸ hy)

/-- Every bounded continuous function on `X` extends to `βX`. -/
theorem exists_extension_unit (f : X →ᵇ ℝ) :
    ∃ F : C(StoneCech X, ℝ), ∀ x, F (stoneCechUnit x) = f x := by
  have hf : ∀ x, f x ∈ Set.Icc (-‖f‖) ‖f‖ := fun x => abs_le.1 (f.norm_coe_le_norm x)
  have hc : Continuous fun x => (⟨f x, hf x⟩ : Set.Icc (-‖f‖) ‖f‖) := f.continuous.subtype_mk _
  refine ⟨⟨fun p => ((stoneCechExtend hc p : Set.Icc (-‖f‖) ‖f‖) : ℝ),
    continuous_subtype_val.comp (continuous_stoneCechExtend hc)⟩, fun x => ?_⟩
  change ((stoneCechExtend hc (stoneCechUnit x) : Set.Icc (-‖f‖) ‖f‖) : ℝ) = f x
  rw [stoneCechExtend_stoneCechUnit]

/-- **From 4 to 3**: integrate the continuous extensions. -/
theorem HasInvariantMeasure.hasInvariantMean (h : HasInvariantMeasure Γ X) : HasInvariantMean Γ X := by
  obtain ⟨ν, hν, _, hinv⟩ := h
  choose E hE using fun f : X →ᵇ ℝ => exists_extension_unit f
  -- a continuous function on `βX` is determined by its values on `X`
  have huniq : ∀ {F G : StoneCech X → ℝ}, Continuous F → Continuous G →
      (∀ x : X, F (stoneCechUnit x) = G (stoneCechUnit x)) → F = G := fun hF hG hFG =>
    denseRange_stoneCechUnit.equalizer hF hG (funext hFG)
  have hint : ∀ f, Integrable (E f) ν := fun f =>
    (BoundedContinuousFunction.mkOfCompact (E f)).integrable ν
  refine ⟨{ toFun := fun f => ∫ p, E f p ∂ν
            map_add' := fun f g => ?_
            map_smul' := fun c f => ?_ }, fun f hf => ?_, ?_, fun g f => ?_⟩
  · have h1 : (E (f + g) : StoneCech X → ℝ) = fun p => E f p + E g p :=
      huniq (map_continuous _) ((map_continuous (E f)).add (map_continuous (E g))) fun x => by
        rw [hE, hE, hE]
        rfl
    rw [h1]
    exact integral_add (hint f) (hint g)
  · have h1 : (E (c • f) : StoneCech X → ℝ) = fun p => c * E f p :=
      huniq (map_continuous _) (continuous_const.mul (map_continuous (E f))) fun x => by
        rw [hE, hE]
        rfl
    rw [h1]
    exact integral_const_mul c _
  · refine integral_nonneg fun p => ?_
    refine denseRange_stoneCechUnit.induction_on (p := fun p => 0 ≤ E f p) p
      (isClosed_le continuous_const (map_continuous _)) fun x => ?_
    rw [hE]
    exact hf x
  · have h1 : (E 1 : StoneCech X → ℝ) = fun _ => 1 :=
      huniq (map_continuous _) continuous_const fun x => by rw [hE]; rfl
    change ∫ p, E 1 p ∂ν = 1
    rw [h1, integral_const, probReal_univ, one_smul]
  · have hgc : Continuous fun p : StoneCech X => g • p := continuous_const_smul g
    have h1 : (E (translate g f) : StoneCech X → ℝ) = fun p => E f (g • p) :=
      huniq (map_continuous _) ((map_continuous _).comp hgc) fun x => by
        rw [hE, smul_unit, hE]
        rfl
    change ∫ p, E (translate g f) p ∂ν = ∫ p, E f p ∂ν
    rw [h1]
    conv_rhs => rw [← hinv g]
    exact (integral_map hgc.measurable.aemeasurable (map_continuous _).aestronglyMeasurable).symm

/-! ### Corollary 8.3 -/

/-- **Corollary 8.3 (invariant means).** A group acts by homeomorphisms on a countable regular
Hausdorff space `X`. The following are equivalent.

1. There is an invariant finitely additive probability on all subsets of `X`.
2. There is one on the clopen subsets of `X`.
3. There is an invariant mean on `C_b(X)`.
4. There is an invariant regular Borel probability on the Stone–Čech compactification of `X`. -/
theorem corollary83 [T2Space X] [RegularSpace X] [Countable X] :
    [HasInvariantProb Γ (Set.univ : Set (Set X)), HasInvariantProb Γ {E : Set X | IsClopen E},
      HasInvariantMean Γ X, HasInvariantMeasure Γ X].TFAE := by
  classical
  tfae_have 1 → 3 := by
    intro h
    -- expansion would give a decomposition
    have h1 : ¬∃ (S : Finset Γ) (ε : ℝ), 0 < ε ∧
        ∀ F : Finset X, (1 + ε) * (F.card : ℝ) ≤ (S • F).card := by
      rintro ⟨S₀, ε, hε, hS₀⟩
      obtain ⟨S, h1, hinv, hS⟩ := symmetric_of_expansion hε hS₀ (2 * 2)
      obtain ⟨P, hD, _⟩ := clopen_decomposition (J := Fin 2) (X := X) h1
        (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]; exact expansion_inv hinv hS)
      exact hD.not_hasInvariantProb (by rw [Fintype.card_fin]) (𝒜 := Set.univ) trivial
        (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) h
    obtain ⟨M, hone, hpos, hadd, hmul, hinv⟩ := exists_mean h1
    have hb : ∀ f : X →ᵇ ℝ, IsBdd f := fun f => ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩
    exact ⟨{ toFun := fun f => M f
             map_add' := fun f g => hadd f g (hb f) (hb g)
             map_smul' := fun c f => hmul c f (hb f) },
      fun f hf => hpos f (hb f) hf, hone, fun g f => hinv g f (hb f)⟩
  tfae_have 3 → 2 := HasInvariantMean.hasInvariantProb
  tfae_have 3 → 4 := HasInvariantMean.hasInvariantMeasure
  tfae_have 4 → 3 := HasInvariantMeasure.hasInvariantMean
  tfae_have 2 → 1 := fun h => by
    have h1 : ¬HasInvariantProb Γ (Set.univ : Set (Set X)) ↔
        ¬HasInvariantProb Γ {E : Set X | IsClopen E} := (theorem81 (Γ := Γ) (X := X)).out 1 2
    by_contra h2
    exact h1.1 h2 h
  tfae_finish

/-- **Corollary 8.3, free actions.** For a free action on a nonempty space each of the four statements
is equivalent to the amenability of the group. -/
theorem corollary83_free [T2Space X] [RegularSpace X] [Countable X] [Nonempty X]
    (hfree : IsFreeAction Γ X) : HasInvariantProb Γ (Set.univ : Set (Set X)) ↔ IsAmenable Γ := by
  refine ⟨fun h => ?_, fun h => h.hasInvariantProb⟩
  by_contra hΓ
  obtain ⟨S, _, _, hS⟩ := corollary82_nonamenable hΓ le_rfl
  obtain ⟨P, hD, _⟩ := hS X hfree
  exact hD.not_hasInvariantProb (by rw [Fintype.card_fin]) (𝒜 := Set.univ) trivial
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) h

end Topological

/-- **Countable groups with a topology** (after Corollary 8.3). Let a countable group carry a regular
Hausdorff topology for which the left translations are continuous. There is a left-invariant mean on
the bounded continuous functions exactly when the abstract group is amenable. -/
theorem invariantMean_iff_amenable {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [T2Space G] [RegularSpace G] [Countable G] :
    HasInvariantMean G G ↔ IsAmenable G :=
  (corollary83 (Γ := G) (X := G)).out 3 1

end Paper1
