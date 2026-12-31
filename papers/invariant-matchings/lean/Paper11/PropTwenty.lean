import Paper11.LemmaSixteen
import Paper11.LoadsOnL
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Paper 11: Proposition 20 (Section 12)

For `q > 1` there is a choice of the arms that gives a minimal forest with an invariant probability of full support, such that every Borel count on either side is a multiple of `q`. On the
set `L` the first `n` arms have the total load `k / q` almost everywhere, for every Borel load that covers a side. The argument uses the load only up to a set of measure zero.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges
open scoped ENNReal

/-- A space with a filling pair has no isolated points. -/
theorem FillsOn.noIsolated {W F Γ : Type*} [TopologicalSpace W] [T1Space W] [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ : Charge W (F × Γ)}
    (h : FillsOn κ univ) (x : W) : ¬ IsOpen ({x} : Set W) := fun hx => by
  have hc : IsClopen ({x} : Set W) := ⟨isClosed_singleton, hx⟩
  have h0 := h.pos {x} (subset_univ _) hc (singleton_nonempty x)
  obtain ⟨V, hV, -, h1⟩ := h.fill {x} (subset_univ _) hc _ (half_pos h0) (half_lt_self h0) 0
  have h2 : V.Nonempty := Charge.nonempty_of_pos (κ := κ) (by rw [h1]; exact half_pos h0)
  rw [(subset_singleton_iff_eq.1 hV).resolve_left h2.ne_empty] at h1
  have h3 := congrArg Prod.fst h1
  change (κ {x}).1 = (κ {x}).1 / 2 at h3
  linarith

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q) {θ : X.Choices}

section Load

variable {k : ℕ} {f : Names p → X.V → ℕ} (hf : X.AePerfect θ k f)

/-- The combination of the deviations of the arms with the coefficients `c_j`. -/
noncomputable def comb (θ : X.Choices) (f : Names p → X.V → ℕ) (k : ℕ) (v : X.V) : ℝ := ∑ j : Fin p.d, (coef n j : ℝ) * X.dev θ f k (armName false j) v

include hf in
theorem measurable_comb : Measurable (X.comb θ f k) := Finset.measurable_fun_sum _ fun j _ => (X.measurable_dev hf (armName false j)).const_mul _

include hf in
theorem comb_bound (v : X.V) : |X.comb θ f k v| ≤ ∑ _ : Fin p.d, (p.d : ℝ) * (p.d * k) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_coef_le j X.n_lt.le) (X.dev_bound hf _ v) (abs_nonneg _) (Nat.cast_nonneg _)

theorem measurable_wanted {R : Set X.V} (hR : IsClosed R) (e : Bool) (j : Fin p.d) : Measurable (X.wanted R e j) := by
  cases e
  · exact ((measurable_const (a := (1 : ℝ))).indicator (X.isClosed_LV.inter hR).measurableSet).const_mul _
  · exact measurable_const

theorem wanted_bound (R : Set X.V) (e : Bool) (j : Fin p.d) (v : X.V) : |X.wanted R e j v| ≤ p.d := by
  cases e
  · change |(coef n j : ℝ) * (X.LV ∩ R).indicator 1 v| ≤ p.d
    by_cases h : v ∈ X.LV ∩ R
    · rw [indicator_of_mem h, Pi.one_apply, mul_one]; exact abs_coef_le j X.n_lt.le
    · rw [indicator_of_notMem h, mul_zero, abs_zero]; exact Nat.cast_nonneg _
  · change |(0 : ℝ)| ≤ p.d
    rw [abs_zero]; exact Nat.cast_nonneg _

include hf in
/-- **The estimate of Section 12**: the integral of the combination over a clopen part of `L` is at most the bound of the deviations times the error of a potential. -/
theorem abs_integral_le {R : Set X.V} (hR : IsClopen R) {ε : ℝ} (hε : 0 < ε) (hθ : θ ∈ X.Approx R ε) : |∫ v in X.LV ∩ R, X.comb θ f k v ∂X.vol| ≤ p.d * k * ε := by
  obtain ⟨P, hP, hPs, herr⟩ := hθ
  have hmLR : MeasurableSet (X.LV ∩ R) := (X.isClosed_LV.inter hR.1).measurableSet
  obtain ⟨D, hD⟩ : ∃ D, ∀ v, |P v| ≤ D := by
    obtain ⟨D, hD⟩ := (hP.range_finite.image abs).bddAbove
    exact ⟨D, fun v => hD ⟨_, ⟨v, rfl⟩, rfl⟩⟩
  -- the functions
  let G : Bool → Fin p.d → X.V → ℝ := fun e j v => P ((X.sys θ).t (armName e j) v) - P v
  let E : Bool → Fin p.d → X.V → ℝ := fun e j v => G e j v - X.wanted R e j v
  let A : Bool → Fin p.d → X.V → ℝ := fun e j => X.dev θ f k (armName e j)
  have hPm : Measurable P := hP.continuous.measurable
  have hGm : ∀ e j, Measurable (G e j) := fun e j => (hPm.comp ((X.top_sys θ).cont _).measurable).sub hPm
  have hEm : ∀ e j, Measurable (E e j) := fun e j => (hGm e j).sub (X.measurable_wanted hR.1 e j)
  have hAm : ∀ e j, Measurable (A e j) := fun e j => X.measurable_dev hf _
  have hGb : ∀ e j v, |G e j v| ≤ D + D := fun e j v => (abs_sub _ _).trans (add_le_add (hD _) (hD _))
  have hEb : ∀ e j v, |E e j v| ≤ D + D + p.d := fun e j v => (abs_sub _ _).trans (add_le_add (hGb e j v) (X.wanted_bound R e j v))
  have hAb : ∀ e j v, |A e j v| ≤ p.d * k := fun e j v => X.dev_bound hf _ v
  have h0 : (0 : ℝ) ≤ p.d * k := by positivity
  have hAEi : ∀ e j, Integrable (fun v => A e j v * E e j v) X.vol := fun e j => integrable_of_bdd ((hAm e j).mul (hEm e j)) (D := p.d * k * (D + D + p.d)) fun v => by
    rw [abs_mul]; exact mul_le_mul (hAb e j v) (hEb e j v) (abs_nonneg _) h0
  have hAGi : ∀ e j, Integrable (fun v => A e j v * G e j v) X.vol := fun e j => integrable_of_bdd ((hAm e j).mul (hGm e j)) (D := p.d * k * (D + D)) fun v => by
    rw [abs_mul]; exact mul_le_mul (hAb e j v) (hGb e j v) (abs_nonneg _) h0
  have hEi : ∀ e j, Integrable (E e j) X.vol := fun e j => integrable_of_bdd (hEm e j) (hEb e j)
  -- the error as a real number
  let err' : Bool → ℝ := fun e => ∑ j, ∫ v in range (X.ce e), |E e j v| ∂X.vol
  have herr' : err' false + err' true ≤ ε := by
    have h1 : ∀ e j, ENNReal.ofReal (∫ v in range (X.ce e), |E e j v| ∂X.vol) = ∫⁻ v in range (X.ce e), ENNReal.ofReal |E e j v| ∂X.vol := fun e j =>
      ofReal_integral_eq_lintegral_ofReal (hEi e j).abs.integrableOn (ae_of_all _ fun v => abs_nonneg _)
    have hn : ∀ e j, 0 ≤ ∫ v in range (X.ce e), |E e j v| ∂X.vol := fun e j => integral_nonneg fun v => abs_nonneg _
    have h2 : X.err θ R P = ENNReal.ofReal (err' false + err' true) := by
      have h3 : err' false + err' true = ∑ e, ∑ j, ∫ v in range (X.ce e), |E e j v| ∂X.vol := by rw [Fintype.sum_bool, add_comm]
      rw [h3, ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun j _ => hn e j]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hn e j]
      exact Finset.sum_congr rfl fun j _ => (h1 e j).symm
    rw [h2] at herr
    exact ((ENNReal.ofReal_lt_ofReal_iff hε).1 herr).le
  have hAE : ∀ e, |∑ j, ∫ v in range (X.ce e), A e j v * E e j v ∂X.vol| ≤ p.d * k * err' e := fun e => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    change _ ≤ p.d * k * ∑ j, ∫ v in range (X.ce e), |E e j v| ∂X.vol
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hAEi e j).abs.integrableOn ((hEi e j).abs.const_mul _).integrableOn fun v => ?_)
    change |A e j v * E e j v| ≤ p.d * k * |E e j v|
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hAb e j v) (abs_nonneg _)
  -- the combination
  have h1 : ∫ v in X.LV ∩ R, X.comb θ f k v ∂X.vol = ∑ j, ∫ v in range (X.ce false), A false j v * X.wanted R false j v ∂X.vol := by
    have hAwi : ∀ j, Integrable (fun v => A false j v * X.wanted R false j v) X.vol := fun j =>
      integrable_of_bdd ((hAm false j).mul (X.measurable_wanted hR.1 false j)) (D := p.d * k * p.d) fun v => by
        rw [abs_mul]; exact mul_le_mul (hAb false j v) (X.wanted_bound R false j v) (abs_nonneg _) h0
    rw [← integral_finsetSum _ fun j _ => (hAwi j).integrableOn, ← integral_indicator hmLR, ← integral_indicator (X.emb_ce false).isClopen_range.1.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hw : ∀ j, X.wanted R false j v = (coef n j : ℝ) * (X.LV ∩ R).indicator 1 v := fun j => rfl
    by_cases hv : v ∈ X.LV ∩ R
    · change (X.LV ∩ R).indicator _ v = (range (X.ce false)).indicator _ v
      rw [indicator_of_mem hv, indicator_of_mem (X.LV_subset hv.1)]
      change ∑ j : Fin p.d, (coef n j : ℝ) * X.dev θ f k (armName false j) v = ∑ j, A false j v * X.wanted R false j v
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw, indicator_of_mem hv, Pi.one_apply, mul_one, mul_comm]
    · change (X.LV ∩ R).indicator _ v = (range (X.ce false)).indicator _ v
      rw [indicator_of_notMem hv]
      by_cases hv' : v ∈ range (X.ce false)
      · rw [indicator_of_mem hv']
        change 0 = ∑ j, A false j v * X.wanted R false j v
        exact (Finset.sum_eq_zero fun j _ => by rw [hw, indicator_of_notMem hv, mul_zero, mul_zero]).symm
      · rw [indicator_of_notMem hv']
  have h2 : ∑ j, ∫ v in range (X.ce false), A false j v * X.wanted R false j v ∂X.vol =
      ∑ j, ∫ v in range (X.ce false), A false j v * G false j v ∂X.vol - ∑ j, ∫ v in range (X.ce false), A false j v * E false j v ∂X.vol := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (hAGi false j).integrableOn (hAEi false j).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change A false j v * X.wanted R false j v = A false j v * G false j v - A false j v * (G false j v - X.wanted R false j v)
    ring
  have h3 : ∑ j, ∫ v in range (X.ce false), A false j v * G false j v ∂X.vol = ∑ j, ∫ v in range (X.ce true), A true j v * E true j v ∂X.vol := by
    refine (X.formula12_arms hf hP hPs).trans (Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun v => ?_))
    change A true j v * G true j v = A true j v * (G true j v - 0)
    rw [sub_zero]
  rw [h1, h2, h3]
  calc _ ≤ |∑ j, ∫ v in range (X.ce true), A true j v * E true j v ∂X.vol| + |∑ j, ∫ v in range (X.ce false), A false j v * E false j v ∂X.vol| := abs_sub _ _
    _ ≤ p.d * k * err' true + p.d * k * err' false := add_le_add (hAE true) (hAE false)
    _ = p.d * k * (err' false + err' true) := by ring
    _ ≤ p.d * k * ε := mul_le_mul_of_nonneg_left herr' h0

include hf in
/-- **The combination vanishes almost everywhere on `L`.** -/
theorem comb_ae_zero (hθ : ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε) : ∀ᵐ v ∂(X.vol.restrict X.LV), X.comb θ f k v = 0 := by
  refine ae_zero_of_clopen (X.measurable_comb hf) (integrable_of_bdd (X.measurable_comb hf) (X.comb_bound hf)) fun R hR => ?_
  rw [Measure.restrict_restrict hR.1.measurableSet, inter_comm]
  have h0 : (0 : ℝ) ≤ p.d * k := by positivity
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  have h1 := X.abs_integral_le hf hR (ε := ε / (p.d * k + 1)) (by positivity) (hθ R hR _ (by positivity))
  refine h1.trans ?_
  rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

include hf in
/-- At a center on side `0` only the arms contribute to the incident sum. -/
theorem sum_center (c : X.Ctr false) : ∑ i, f i (X.ce false c) = ∑ j, f (armName false j) (X.ce false c) := by
  rw [sum_names, Finset.sum_eq_zero fun i _ => hf.off _ _ (X.mem_inherited_ce θ), zero_add, Fintype.sum_bool,
    Finset.sum_eq_zero fun j _ => hf.off _ _ fun h => Bool.noConfusion ((X.mem_arm_ce θ).1 h), zero_add]

include hf in
/-- **The loads on `L`** (Proposition 20). Almost everywhere on `L` the first `n` arms have the total load `k / q`. -/
theorem loads_on_L (hθ : ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε) :
    ∀ᵐ v ∂(X.vol.restrict X.LV), q * ∑ j : Fin p.d, (if j.1 < n then f (armName false j) v else 0) = k := by
  classical
  have h1 : ∀ᵐ v ∂(X.vol.restrict X.LV), ∑ i, f i v = k := ae_restrict_of_ae hf.total
  filter_upwards [X.comb_ae_zero hf hθ, h1, ae_restrict_mem X.isClosed_LV.measurableSet] with v h2 h3 h4
  obtain ⟨c, rfl⟩ := X.LV_subset h4
  rw [X.sum_center hf] at h3
  have hd0 : (p.d : ℤ) ≠ 0 := by have h := p.three_le; omega
  -- the combination of the loads
  have h5 : ∑ j : Fin p.d, coef n j * (f (armName false j) (X.ce false c) : ℤ) = 0 := by
    have h6 : ((∑ j : Fin p.d, coef n j * ((p.d : ℤ) * (f (armName false j) (X.ce false c) : ℤ) - k) : ℤ) : ℝ) = 0 := by
      rw [← h2, comb]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [X.dev_of_mem ((X.mem_arm_ce θ).2 rfl)]
    have h7 : ∑ j : Fin p.d, coef n j * ((p.d : ℤ) * (f (armName false j) (X.ce false c) : ℤ) - k) = 0 := by exact_mod_cast h6
    have h8 : ∑ j : Fin p.d, coef n j * ((p.d : ℤ) * (f (armName false j) (X.ce false c) : ℤ) - k) =
        p.d * ∑ j : Fin p.d, coef n j * (f (armName false j) (X.ce false c) : ℤ) - (∑ j : Fin p.d, coef n j) * k := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h8, sum_coef X.hd (by have h := X.hq; omega), zero_mul, sub_zero] at h7
    exact (mul_eq_zero.1 h7).resolve_left hd0
  have h9 := first_sum_of_vanishing X.hd X.hn (l := fun j => (f (armName false j) (X.ce false c) : ℤ)) (k := k) (by exact_mod_cast h3) h5
  have h10 : ((q * ∑ j : Fin p.d, (if j.1 < n then f (armName false j) (X.ce false c) else 0) : ℕ) : ℤ) = k := by
    rw [← h9]; push_cast; rfl
  exact_mod_cast h10

include hf in
/-- **The count of an almost everywhere perfect load is a multiple of `q`.** -/
theorem dvd_of_aePerfect (hθ : ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε) : q ∣ k := by
  have h1 : (X.vol.restrict X.LV) univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact X.vol_LV_pos.ne'
  have : (ae (X.vol.restrict X.LV)).NeBot := ae_neBot.2 fun h => h1 (by rw [h]; rfl)
  obtain ⟨v, hv⟩ := (X.loads_on_L hf hθ).exists
  exact ⟨_, hv.symm⟩

end Load

/-! ### The proposition -/

/-- **The good choices.** Outside a meager set of choices the graph is a minimal forest and all approximations of Lemma 19 exist. -/
theorem exists_good : ∃ θ : X.Choices, (X.sys θ).Forest ∧
    (∀ A : Set X.V, IsClosed A → A.Nonempty → (∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) → A = univ) ∧
      ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε := by
  have := (X.choices_space).2
  have := (X.choices_space).1
  obtain ⟨h1, h2⟩ := X.lemma16_connects
  obtain ⟨-, G, hG, hGd, h3⟩ := X.lemma19
  let G₁ : Set X.Choices := ⋂ m, {θ | (X.sys θ).NoCyc m}
  let G₂ : Set X.Choices := ⋂ m₀, {θ | ∃ m, m₀ ≤ m ∧ X.Connects (θ X.farArm).1 m}
  have hG₁ : IsGδ G₁ := IsGδ.iInter_of_isOpen fun m => X.isOpen_noCyc m
  have hG₂ : IsGδ G₂ := IsGδ.iInter_of_isOpen fun m => (h1 m).1
  have hd₁ : Dense G₁ := dense_iInter_of_isOpen (fun m => X.isOpen_noCyc m) fun m => X.dense_noCyc m
  have hd₂ : Dense G₂ := dense_iInter_of_isOpen (fun m => (h1 m).1) fun m => (h1 m).2
  obtain ⟨θ, ⟨h4, h5⟩, h6⟩ := ((hd₁.inter_of_Gδ hG₁ hG₂ hd₂).inter_of_Gδ (hG₁.inter hG₂) hG hGd).nonempty
  exact ⟨θ, Sys.forest_iff.2 fun m => mem_iInter.1 h4 m, h2 θ fun m₀ => mem_iInter.1 h5 m₀, h3 θ h6⟩

/-- The colored graph of a choice of the arms that gives a forest. -/
noncomputable def graph (θ : X.Choices) (hF : (X.sys θ).Forest) := (X.paint θ).graph (X.top_sys θ) hF

/-- The vertex space is a Cantor space. -/
theorem isCantor_V : IsCantor X.V := isCantor_of ⟨X.univ_nonempty.choose⟩ fun v => (X.fillsOn_val 0).noIsolated v

/-- **Proposition 20.** For `q > 1` there is a choice of the arms giving a minimal `d`-regular forest with an invariant probability of full support such that every Borel matching covering
either side on `k` copies has `q ∣ k`. On the set `L`, which has positive measure, the first `n` arms have total load `k / q` almost everywhere. -/
theorem proposition20 : ∃ (θ : X.Choices) (hF : (X.sys θ).Forest), (X.graph θ hF).IsForest ∧ (X.graph θ hF).Regular p.d ∧ (X.graph θ hF).Minimal ∧
    (X.graph θ hF).HasFullSupportInvariantProb ∧ (∀ s, ∀ k ∈ (X.graph θ hF).borelSide s, q ∣ k) ∧ 0 < X.vol X.LV ∧
      ∀ s k f, Covers (X.sys θ) X.sideV s k f → (∀ i, IsBorelMap (f i)) →
        ∀ᵐ v ∂(X.vol.restrict X.LV), q * ∑ j : Fin p.d, (if j.1 < n then f (armName false j) v else 0) = k := by
  obtain ⟨θ, hF, hmin, happ⟩ := X.exists_good
  have hmeas : ∀ {f : Names p → X.V → ℕ}, (∀ i, IsBorelMap (f i)) → ∀ i, Measurable (f i) := fun h i => isBorelMap_iff_measurable.1 (h i)
  refine ⟨θ, hF, (X.paint θ).isForest (X.top_sys θ) hF, (X.paint θ).regular (X.top_sys θ) hF fun v => X.card_act θ v, (X.paint θ).minimal (X.top_sys θ) hF hmin,
    (X.paint θ).fullSupport (X.top_sys θ) hF (ν := X.massV) (fun U hU hne => X.massV_pos hU hne) X.univ_nonempty (X.preserves_massV θ), fun s k hk => ?_, X.vol_LV_pos,
    fun s k f hf hb => X.loads_on_L (X.aePerfect_of_covers θ hf (hmeas hb)) happ⟩
  obtain ⟨f, hf, hb⟩ := ((X.paint θ).mem_borelSide (X.top_sys θ) hF).1 hk
  exact X.dvd_of_aePerfect (X.aePerfect_of_covers θ hf (hmeas hb)) happ

end Star

end Paper11
