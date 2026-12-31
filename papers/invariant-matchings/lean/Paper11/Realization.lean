import Paper11.CorollaryC
import Paper11.Necessity
import Paper11.StarSpectra
import Paper11.TailLoads

/-!
# Paper 11: the forests of Theorem A (Sections 8 and 13)

For `q = 1` we take the forest `Y` with one layer, and for `q > 1` the graph of Proposition 20. Both are minimal forests with `d + 1` colors and an invariant probability of full
support, they have the prescribed spectra, and they satisfy the statements of Corollary C.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 PartialForests BlockTreeSpec Charges Topology

/-- **What the construction provides**: a minimal forest on a Cantor space with an invariant probability of full support and its Borel extension `μ`, the spectra of the classification,
instructions of Baire class one for all Borel counts, and the two statements of Corollary C. -/
structure Realizes {V I : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [Fintype I] (G : ColorGraph V I) (ν : G.InvariantProb) (μ : Measure V) (d : ℕ)
    (M T₀ T₁ : AddSubmonoid ℕ) : Prop where
  cantor : IsCantor V
  forest : G.IsForest
  regular : G.Regular d
  minimal : G.Minimal
  support : ∀ U, IsClopen U → U.Nonempty → 0 < ν.val U
  prob : IsProbabilityMeasure μ
  extension : ∀ U, IsClopen U → μ U = ENNReal.ofReal (ν.val U)
  spectra : Spectra G M T₀ T₁
  baireSide_zero : G.baireSide false = T₀
  baireSide_one : G.baireSide true = T₁
  bairePerfect : G.bairePerfect = (T₀ : Set ℕ) ∩ T₁
  /-- the first statement of Corollary C -/
  conull : ∀ (W : Set V) (hW : Invariant G W), MeasurableSet W → μ Wᶜ = 0 →
    (∀ s, (restrict G W hW).borelSide s ⊆ {k | mgcd T₀ ∣ k}) ∧ (restrict G W hW).borelPerfect ⊆ {k | mgcd T₀ ∣ k}
  /-- the second statement of Corollary C -/
  common : ∃ (W : Set V) (hW : Invariant G W), IsGδ W ∧ Dense W ∧ μ Wᶜ = 0 ∧ (restrict G W hW).clopenPerfect = {k | mgcd T₀ ∣ k} ∧
    (restrict G W hW).borelPerfect = {k | mgcd T₀ ∣ k} ∧ ∀ s, (restrict G W hW).borelSide s = {k | mgcd T₀ ∣ k}

section Core

variable {I X C : Type} [Fintype I] [Fintype C] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {M : Sys I X} (Q : Paint M C) (hM : M.Top) (hF : M.Forest) {F : Subfield ℝ} {ν₀ : Charge X F} {μ₀ : Measure X} [IsFiniteMeasure μ₀]
  (hμ₀ : ∀ U, IsClopen U → μ₀ U = ENNReal.ofReal (ν₀ U : ℝ))
include hμ₀

include hM in
omit [Fintype I] [Fintype C] in
/-- The edges preserve the measure that extends an invariant mass. -/
theorem preserved_of_mass (hinv : ∀ i, PreservesOn ν₀ (M.act i) (M.t i)) : Preserved M Q.side μ₀ where
  top := hM
  side_lc := Q.side_lc
  changes := Q.changes
  pres i := by
    have hcont := hM.cont i
    have hact := hM.clopen i
    refine ⟨hcont.measurable, map_eq_of_clopen hcont fun U hU => ?_⟩
    rw [Measure.restrict_apply (hU.preimage hcont).1.measurableSet, Measure.restrict_apply hU.1.measurableSet]
    have h1 : M.t i ⁻¹' U ∩ M.act i = M.t i ⁻¹' (U ∩ M.act i) := by
      ext v
      exact ⟨fun h => ⟨h.1, Sys.t_mem h.2⟩, fun h => ⟨h.1, Sys.t_mem_iff.1 h.2⟩⟩
    have h2 := hinv i (U ∩ M.act i) inter_subset_right (hU.inter hact)
    rw [h1, hμ₀ _ ((hU.inter hact).preimage hcont), hμ₀ _ (hU.inter hact), h2]

variable (hpos : ∀ U, IsClopen U → U.Nonempty → 0 < ν₀ U) (hX : (univ : Set X).Nonempty) (hinv : ∀ i, PreservesOn ν₀ (M.act i) (M.t i))

omit [Fintype C] in
/-- **The normalized measure** extends the invariant probability and has the same null sets. -/
theorem exists_normalized : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∀ U, IsClopen U → μ U = ENNReal.ofReal ((Q.invariantProb hM hF hpos hX hinv).val U)) ∧
    ∀ A, μ A = 0 ↔ μ₀ A = 0 := by
  have h0 : (0 : ℝ) < (ν₀ univ : ℝ) := hpos univ isClopen_univ hX
  have h1 : μ₀ univ = ENNReal.ofReal (ν₀ univ : ℝ) := hμ₀ univ isClopen_univ
  have h2 : μ₀ univ ≠ 0 := by rw [h1]; exact (ENNReal.ofReal_pos.2 h0).ne'
  have h3 : μ₀ univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨(μ₀ univ)⁻¹ • μ₀, ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h2 h3]⟩, fun U hU => ?_, fun A => ?_⟩
  · change _ = ENNReal.ofReal ((ν₀ U : ℝ) / (ν₀ univ : ℝ))
    rw [smul_apply, smul_eq_mul, hμ₀ U hU, h1, ENNReal.ofReal_div_of_pos h0, ENNReal.div_eq_inv_mul]
  · rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.2 h3)]

omit hμ₀ [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Fintype I] [Fintype C] in
/-- A nonempty open set has positive measure. -/
theorem open_ne_zero (hb : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U}) (hμ₀ : ∀ U, IsClopen U → μ₀ U = ENNReal.ofReal (ν₀ U : ℝ))
    (hpos : ∀ U, IsClopen U → U.Nonempty → 0 < ν₀ U) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) : μ₀ U ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, hW, hxW, hWU⟩ := hb.exists_subset_of_mem_open hx hU
  have h1 : 0 < μ₀ W := by rw [hμ₀ W hW]; exact ENNReal.ofReal_pos.2 (hpos W hW ⟨x, hxW⟩)
  exact (h1.trans_le (measure_mono hWU)).ne'

open Classical in
/-- **The common part of both cases.** -/
theorem realizes_core (hcan : IsCantor X) (hmin : (Q.graph hM hF).Minimal) {d : ℕ} (hd : 0 < d) (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d)
    {M₁ T₀ T₁ : AddSubmonoid ℕ} (hs : Spectra (Q.graph hM hF) M₁ T₀ T₁) (h0 : (Q.graph hM hF).baireSide false = T₀) (h1 : (Q.graph hM hF).baireSide true = T₁)
    (hp : (Q.graph hM hF).bairePerfect = (T₀ : Set ℕ) ∩ T₁)
    (hq : ∀ k (f : I → X → ℕ), IsLoad M f → (∀ i x, f i x ≤ k) → (∀ i, Measurable (f i)) → (∀ᵐ x ∂μ₀, ∑ i, f i x = k) → mgcd T₀ ∣ k) {A : Set X} (hA : IsClosed A)
    (hA0 : μ₀ A = 0) (hload : ∀ k, mgcd T₀ ∣ k → ∃ f : I → X → ℕ, IsLoad M f ∧ (∀ x ∉ A, ∑ i, f i x = k) ∧ ∀ i, RelLC Aᶜ (f i)) :
    ∃ μ, Realizes (Q.graph hM hF) (Q.invariantProb hM hF hpos hX hinv) μ d M₁ T₀ T₁ := by
  obtain ⟨μ, hμ, h2, h3⟩ := exists_normalized Q hM hF hμ₀ hpos hX hinv
  have hpr := preserved_of_mass Q hM hμ₀ hinv
  obtain ⟨W, hW, h4, h5, h6, h7⟩ := corollaryC_core Q hM hF hpr (open_ne_zero hcan.clopenBasis hμ₀ hpos) hd hdeg hq hA hA0 hload
  exact ⟨μ, hcan, Q.isForest hM hF, Q.regular hM hF hdeg, hmin,
    fun U hU hne => div_pos (by have h := hpos U hU hne; exact_mod_cast h) (by have h := hpos univ isClopen_univ hX; exact_mod_cast h), hμ, h2, hs, h0, h1, hp,
    fun W hW hm h0 => borel_restrict_dvd Q hM hF hpr hd hdeg hq hW hm ((h3 _).1 h0), W, hW, h4, h5, (h3 _).2 h6, h7⟩

end Core

/-! ### The two cases -/

variable {p : Par} {M T₀ T₁ : AddSubmonoid ℕ}

/-- **The case `q = 1`**: the forest `Y` with one layer. -/
theorem realize_one (h : p.Gen M (fun s => if s then T₁ else T₀) (mgcd T₀)) (hq : mgcd T₀ = 1) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (G : ColorGraph V (Fin (p.d + 1))) (ν : G.InvariantProb) (μ : Measure V),
      Realizes G ν μ p.d M T₀ T₁ := by
  classical
  obtain ⟨S, hL⟩ := exists_single p
  obtain ⟨J⟩ := S.exists_join
  let : MeasurableSpace S.Y := borel S.Y
  have : BorelSpace S.Y := ⟨rfl⟩
  have hd : 0 < p.d := by have := p.three_le; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := J.spectra hL (hq ▸ h)
  -- the measure
  have hpos : ∀ U, IsClopen U → U.Nonempty → 0 < S.mass U := fun U hU hne => S.fillsOn.pos U (subset_univ _) hU hne
  have hX : (univ : Set S.Y).Nonempty := ⟨S.kk false (0, S.p₀), mem_univ _⟩
  obtain ⟨μ₀, hfin, hμ₀⟩ := exists_measure (S.mass.map (S.B.K.subtype : S.B.K →+ ℝ)) fun U hU => by
    rcases U.eq_empty_or_nonempty with rfl | hne
    · rw [Charge.empty]
    · exact (hpos U hU hne).le
  have hμ₁ : ∀ U, IsClopen U → μ₀ U = ENNReal.ofReal (S.mass U : ℝ) := hμ₀
  have hbad : μ₀ S.bad = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨U, hU, hbU, hlt⟩ := S.negl_bad ε hε
    refine (measure_mono hbU).trans ?_
    rw [zero_add, hμ₁ U hU]
    exact (ENNReal.ofReal_le_ofReal hlt.le).trans (le_of_eq ENNReal.ofReal_coe_nnreal)
  have hdeg : ∀ y, (Finset.univ.filter fun n => y ∈ J.sys.act n).card = p.d := fun y => J.card_act_one hL y
  obtain ⟨μ, hμ⟩ := realizes_core (A := S.bad) (T₀ := T₀) J.paint J.top J.forest' hμ₁ hpos hX J.preserves_mass (Frame.isCantor_Y S) J.minimal hd hdeg
    ⟨h1, h2, h3 false, h3 true, h5⟩ (h4 false) (h4 true) h6 (fun k _ _ _ _ _ => by rw [hq]; exact one_dvd k) S.isClosed_bad hbad fun k _ =>
      ⟨(Frame.flowRecipe (plainFlow p k) J fun _ => k).load, Frame.Recipe.isLoad _, fun y hy => Frame.plain_sum J k _ hy fun _ _ _ => rfl,
        fun n => Frame.plain_relLC J _ (IsLocallyConstant.const k) n⟩
  exact ⟨S.Y, inferInstance, inferInstance, inferInstance, _, _, μ, hμ⟩

/-- **The case `q > 1`**: the graph of Proposition 20, for every choice of the arms that gives a minimal forest and the approximations of Lemma 19. -/
theorem Star.realizes {n q : ℕ} (X : Star p n q) (h : p.Gen M (fun s => if s then T₁ else T₀) q) (hq : mgcd T₀ = q) (h1 : ∀ x ∈ T₁, q ∣ x) {θ : X.Choices} (hF : (X.sys θ).Forest)
    (hmin : ∀ A : Set X.V, IsClosed A → A.Nonempty → (∀ i, ∀ v ∈ A, v ∈ (X.sys θ).act i → (X.sys θ).t i v ∈ A) → A = univ)
    (hθ : ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε) : ∃ (ν : (X.graph θ hF).InvariantProb) (μ : Measure X.V), Realizes (X.graph θ hF) ν μ p.d M T₀ T₁ := by
  classical
  have hd : 0 < p.d := by have := p.three_le; omega
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := X.spectra θ h (fun s x hx => by cases s; exacts [hq ▸ mgcd_dvd hx, h1 x hx]) hF hθ
  obtain ⟨μ, hμ⟩ := realizes_core (A := X.badV) (T₀ := T₀) (X.paint θ) (X.top_sys θ) hF (fun U hU => X.vol_clopen hU) (fun U hU hne => X.massV_pos hU hne) X.univ_nonempty
    (X.preserves_massV θ) X.isCantor_V ((X.paint θ).minimal (X.top_sys θ) hF hmin) hd (X.card_act θ) ⟨h2, h3, h4 false, h4 true, h6⟩ (h5 false) (h5 true) h7
    (fun k f hf hle hm ht => hq.symm ▸ X.dvd_of_aePerfect ⟨hf, hle, hm, ht⟩ hθ) X.isClosed_badV X.vol_badV fun k hk => X.exists_tail_load θ (hq ▸ hk)
  exact ⟨_, μ, hμ⟩

/-- **The case `q > 1`**, existence. -/
theorem realize_many (h : p.Gen M (fun s => if s then T₁ else T₀) (mgcd T₀)) (hq : 1 < mgcd T₀) (hqd : mgcd T₀ ∣ p.d) (h1 : ∀ x ∈ T₁, mgcd T₀ ∣ x) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (G : ColorGraph V (Fin (p.d + 1))) (ν : G.InvariantProb) (μ : Measure V),
      Realizes G ν μ p.d M T₀ T₁ := by
  have hd : 0 < p.d := by have := p.three_le; omega
  obtain ⟨n, hn⟩ := hqd
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn; omega
  obtain ⟨X⟩ := exists_star p hn hq hn0
  obtain ⟨θ, hF, hmin, hθ⟩ := X.exists_good
  obtain ⟨ν, μ, hμ⟩ := X.realizes h rfl h1 hF hmin hθ
  exact ⟨X.V, inferInstance, inferInstance, inferInstance, _, ν, μ, hμ⟩

/-- **The construction** for every triple of monoids with the conditions of Theorem A. -/
theorem exists_realization {d : ℕ} (hd : 3 ≤ d) (h : Admissible d M T₀ T₁) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V) (G : ColorGraph V (Fin (d + 1))) (ν : G.InvariantProb) (μ : Measure V),
      Realizes G ν μ d M T₀ T₁ := by
  obtain ⟨p, rfl, hp, -, -⟩ := exists_par hd h
  obtain ⟨h1, h2, -, -⟩ := lemma1 (by omega) h
  have h3 : 0 < mgcd T₀ := Nat.pos_of_dvd_of_pos h2 (by omega)
  rcases Nat.lt_or_ge 1 (mgcd T₀) with h4 | h4
  · exact realize_many hp h4 h2 fun x hx => h1 ▸ mgcd_dvd hx
  · exact realize_one hp (by omega)

end Paper11
