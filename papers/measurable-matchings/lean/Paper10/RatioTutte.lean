import Paper10.SpectralRemarks

/-!
# Paper 10: the theorem of Higgins, Spaas and Tenenbaum in the case without atoms (Section 9)

Let `G` be a regular graph of positive degree `d` on a space without atoms, and suppose that the supremum `m₁` of the quotients of the Laplacian is
at most twice their infimum `m₀`. The paper quotes that (2) then holds for some `c < 1`. We prove it with `c = (3 d - 1) / (3 d + 3)`
(`strictTutte_of_ratio`). Let `s` be the measure of the singletons among the odd components of `G - A`, and `o` the measure of all of them.

* The function that is `1` on the singletons, `-1` on `A` and `0` elsewhere gives `(d + 1) s ≤ (d - 1) μ(A)`, because `m₁ ≤ 2 (d - 1)`.
* Two disjoint sets of measures `p` and `q` without edges between them satisfy `9 p q ≤ (1 - p) (1 - q)`. For one half of the odd components
  and for the rest of `G - A` this gives `o ≤ μ(A)`.

Since every other odd component has at least three points, `ω(A) ≤ (o + 2 s) / 3`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {d : ℕ} [StandardBorelSpace X]
  [IsProbabilityMeasure μ]

theorem ae_adj (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) : ∀ᵐ e ∂edgeMeasure hG, G.Adj e.1 e.2 := by
  have hm : MeasurableSet {e : X × X | G.Adj e.1 e.2}ᶜ := hG.measurable.setOf.compl
  change edgeMeasure hG {e : X × X | G.Adj e.1 e.2}ᶜ = 0
  rw [← lintegral_indicator_one hm, lintegral_edge hG hreg (measurable_one.indicator hm)]
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  rw [tsum_eq_zero_iff]
  exact fun y => indicator_of_notMem (fun h : (x, (y : X)) ∈ {e : X × X | G.Adj e.1 e.2}ᶜ => h y.2) _

/-- `⟨Δ f, f⟩ ≤ m₁ ‖f‖²` for functions with integral zero. -/
theorem lap_inner_le_highest (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {f : X → ℝ} (hf : MemLp f 2 μ) (h0 : ∫ x, f x ∂μ = 0) :
    ∫ x, lap G f x * f x ∂μ ≤ highest μ G * ∫ x, f x ^ 2 ∂μ := by
  by_cases h1 : ∫ x, f x ^ 2 ∂μ = 0
  · have h2 := lap_inner_le hG hreg hf
    rw [h1, mul_zero] at h2 ⊢; exact h2
  · have h2 : 0 < ∫ x, f x ^ 2 ∂μ := lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm h1)
    exact (div_le_iff₀ h2).1 (le_highest hG hreg ⟨f, hf, h0, h1, rfl⟩)

/-- The combination `x 1_P + y 1_Q`. -/
noncomputable def comb (P Q : Set X) (x y : ℝ) (z : X) : ℝ := x * P.indicator 1 z + y * Q.indicator 1 z

section Comb

variable {P Q : Set X} (hP : MeasurableSet P) (hQ : MeasurableSet Q) (x y : ℝ)
include hP hQ

theorem memLp_comb : MemLp (comb P Q x y) 2 μ :=
  ((memLp_indicator_const 2 hP.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top μ P))).const_mul x).add
    ((memLp_indicator_const 2 hQ.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top μ Q))).const_mul y)

theorem integral_comb : ∫ z, comb P Q x y z ∂μ = x * μ.real P + y * μ.real Q := by
  have h1 : ∀ {S : Set X}, MeasurableSet S → Integrable (S.indicator (1 : X → ℝ)) μ := fun hS => (integrable_const (1 : ℝ)).indicator hS
  change ∫ z, (x * P.indicator 1 z + y * Q.indicator 1 z) ∂μ = _
  rw [integral_add ((h1 hP).const_mul x) ((h1 hQ).const_mul y), integral_const_mul, integral_const_mul, integral_indicator_one hP,
    integral_indicator_one hQ]

theorem integral_comb_sq (hPQ : Disjoint P Q) : ∫ z, comb P Q x y z ^ 2 ∂μ = x ^ 2 * μ.real P + y ^ 2 * μ.real Q := by
  rw [← integral_comb hP hQ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (x * P.indicator 1 z + y * Q.indicator 1 z) ^ 2 = x ^ 2 * P.indicator 1 z + y ^ 2 * Q.indicator 1 z
  by_cases h1 : z ∈ P
  · have h2 : z ∉ Q := Set.disjoint_left.1 hPQ h1
    simp [h1, h2]
  · by_cases h2 : z ∈ Q <;> simp [h1, h2]

/-- The square of the norm after subtracting the mean. -/
theorem integral_comb_sub (hPQ : Disjoint P Q) :
    ∫ z, (comb P Q x y z - (x * μ.real P + y * μ.real Q)) ∂μ = 0 ∧
      ∫ z, (comb P Q x y z - (x * μ.real P + y * μ.real Q)) ^ 2 ∂μ =
        x ^ 2 * μ.real P + y ^ 2 * μ.real Q - (x * μ.real P + y * μ.real Q) ^ 2 := by
  have hf := memLp_comb (μ := μ) hP hQ x y
  have hi := hf.integrable one_le_two
  constructor
  · rw [integral_sub hi (integrable_const _), integral_comb hP hQ, integral_const, probReal_univ, one_smul, sub_self]
  · set a := x * μ.real P + y * μ.real Q with ha
    have h1 : ∀ z, (comb P Q x y z - a) ^ 2 = comb P Q x y z ^ 2 - 2 * a * comb P Q x y z + a ^ 2 := fun z => by ring
    have i1 : Integrable (fun z => comb P Q x y z ^ 2 - 2 * a * comb P Q x y z) μ := hf.integrable_sq.sub (hi.const_mul _)
    rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_add i1 (integrable_const _), integral_sub hf.integrable_sq (hi.const_mul _),
      integral_const_mul, integral_comb hP hQ, ← ha, integral_const, probReal_univ, one_smul, integral_comb_sq hP hQ x y hPQ]
    ring

end Comb

/-- **Two sets without edges between them.** If `0 < m₀` and `m₁ ≤ 2 m₀`, then `9 p q ≤ (1 - p) (1 - q)`. -/
theorem nine_mul_le (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (h0 : 0 < lowest μ G) (h1 : highest μ G ≤ 2 * lowest μ G) {P Q : Set X}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hPQ : Disjoint P Q) (hno : ∀ x ∈ P, ∀ y ∈ Q, ¬G.Adj x y) :
    9 * (μ.real P * μ.real Q) ≤ (1 - μ.real P) * (1 - μ.real Q) := by
  set p := μ.real P with hp
  set q := μ.real Q with hq
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hq1 : q ≤ 1 := measureReal_le_one
  -- the Dirichlet forms of `x 1_P + y 1_Q` and `x 1_P - y 1_Q` are equal
  have key : ∀ x y : ℝ, 6 * (x * y * (p * q)) ≤ x ^ 2 * (p * (1 - p)) + y ^ 2 * (q * (1 - q)) := by
    intro x y
    have hE : ∫ z, lap G (comb P Q x (-y)) z * comb P Q x (-y) z ∂μ = ∫ z, lap G (comb P Q x y) z * comb P Q x y z ∂μ := by
      rw [lap_inner hG hreg (memLp_comb hP hQ _ _), lap_inner hG hreg (memLp_comb hP hQ _ _)]
      congr 1
      refine integral_congr_ae ((ae_adj hG hreg).mono fun e he => ?_)
      have h2 : ¬(e.1 ∈ P ∧ e.2 ∈ Q) := fun h => hno _ h.1 _ h.2 he
      have h3 : ¬(e.1 ∈ Q ∧ e.2 ∈ P) := fun h => hno _ h.2 _ h.1 he.symm
      have h4 : ∀ z, z ∈ P → z ∉ Q := fun z hz => Set.disjoint_left.1 hPQ hz
      change (comb P Q x (-y) e.1 - comb P Q x (-y) e.2) ^ 2 = (comb P Q x y e.1 - comb P Q x y e.2) ^ 2
      simp only [comb]
      by_cases a1 : e.1 ∈ P
      · have b1 := h4 _ a1
        have b2 : e.2 ∉ Q := fun h => h2 ⟨a1, h⟩
        by_cases a2 : e.2 ∈ P <;> simp [a1, b1, b2, a2]
      · by_cases a3 : e.1 ∈ Q
        · have b2 : e.2 ∉ P := fun h => h3 ⟨a3, h⟩
          by_cases a4 : e.2 ∈ Q <;> simp [a1, a3, b2, a4]
        · by_cases a2 : e.2 ∈ P
          · have b2 := h4 _ a2
            simp [a1, a3, a2, b2]
          · by_cases a4 : e.2 ∈ Q <;> simp [a1, a3, a2, a4]
    have hf := memLp_comb (μ := μ) hP hQ x y
    have hf' := memLp_comb (μ := μ) hP hQ x (-y)
    obtain ⟨e1, e2⟩ := integral_comb_sub (μ := μ) hP hQ x y hPQ
    obtain ⟨e3, e4⟩ := integral_comb_sub (μ := μ) hP hQ x (-y) hPQ
    have h2 := spectralGap_lowest hG hreg _ (hf'.sub (memLp_const (x * μ.real P + -y * μ.real Q))) e3
    have h3 := lap_inner_le_highest hG hreg (hf.sub (memLp_const (x * μ.real P + y * μ.real Q))) e1
    have h2' : lowest μ G * ∫ z, (comb P Q x (-y) z - (x * μ.real P + -y * μ.real Q)) ^ 2 ∂μ ≤
        ∫ z, lap G (comb P Q x (-y)) z * comb P Q x (-y) z ∂μ := by
      rw [← lap_inner_sub_const hG hreg hf' (x * μ.real P + -y * μ.real Q)]; exact h2
    have h3' : ∫ z, lap G (comb P Q x y) z * comb P Q x y z ∂μ ≤
        highest μ G * ∫ z, (comb P Q x y z - (x * μ.real P + y * μ.real Q)) ^ 2 ∂μ := by
      rw [← lap_inner_sub_const hG hreg hf (x * μ.real P + y * μ.real Q)]; exact h3
    rw [e4, hE] at h2'
    rw [e2] at h3'
    have h4 : 0 ≤ x ^ 2 * p + y ^ 2 * q - (x * p + y * q) ^ 2 := by rw [← e2]; exact integral_nonneg fun z => sq_nonneg _
    have h5 := h2'.trans (h3'.trans (mul_le_mul_of_nonneg_right h1 h4))
    have h6 : x ^ 2 * p + (-y) ^ 2 * q - (x * p + -y * q) ^ 2 ≤ 2 * (x ^ 2 * p + y ^ 2 * q - (x * p + y * q) ^ 2) := by
      rw [mul_assoc, mul_left_comm] at h5
      exact le_of_mul_le_mul_left h5 h0
    nlinarith
  -- choose the two numbers
  have h2 := key √(q * (1 - q)) √(p * (1 - p))
  have a1 : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
  have a2 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  rw [Real.sq_sqrt a1, Real.sq_sqrt a2] at h2
  set r := √(q * (1 - q)) * √(p * (1 - p)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = p * q * ((1 - p) * (1 - q)) := by rw [hr, mul_pow, Real.sq_sqrt a1, Real.sq_sqrt a2]; ring
  have h3 : 3 * (r * (p * q)) ≤ p * q * ((1 - p) * (1 - q)) := by nlinarith
  have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hpq1 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  rcases eq_or_lt_of_le hpq with h4 | h4
  · rw [← h4, mul_zero]; exact hpq1
  · have h5 : 3 * r ≤ (1 - p) * (1 - q) := by
      have : p * q * (3 * r) ≤ p * q * ((1 - p) * (1 - q)) := by linarith
      exact le_of_mul_le_mul_left this h4
    have h6 : 9 * r ^ 2 ≤ ((1 - p) * (1 - q)) ^ 2 := by nlinarith
    rw [hr2] at h6
    rcases eq_or_lt_of_le hpq1 with h7 | h7
    · rw [← h7] at h5 h6 ⊢
      have h8 : r = 0 := by linarith
      -- then `p = 1` or `q = 1`, and the product vanishes only in the trivial case
      have h9 := mul_eq_zero.1 h7.symm
      exfalso
      rcases h9 with h9 | h9
      · have hp' : p = 1 := by linarith
        have h10 : p + q ≤ 1 := by
          have := measureReal_union (μ := μ) hPQ hQ
          linarith [measureReal_le_one (μ := μ) (s := P ∪ Q)]
        nlinarith
      · have hq' : q = 1 := by linarith
        have h10 : p + q ≤ 1 := by
          have := measureReal_union (μ := μ) hPQ hQ
          linarith [measureReal_le_one (μ := μ) (s := P ∪ Q)]
        nlinarith
    · have h8 : (1 - p) * (1 - q) * (9 * (p * q)) ≤ (1 - p) * (1 - q) * ((1 - p) * (1 - q)) := by nlinarith
      exact le_of_mul_le_mul_left h8 h7

/-- **On a space without atoms `m₀ ≤ d - 1`.** Take a small set `I` and its image `J` under one of the maps that give the edges. Every point of the
union of `I` and `J` has a neighbor in this union. -/
theorem lowest_le_pred {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 0 < d)
    (hreg : ∀ x, deg G x = d) (h0 : ∀ x, μ {x} = 0) : lowest μ G ≤ d - 1 := by
  have hR := hG.isGraph hfin
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  obtain ⟨c, hc, hcol⟩ := exists_coloring hR hφ.injective hφ.measurable
  -- the source of one of the maps has positive measure
  obtain ⟨i, hi⟩ : ∃ i, 0 < μ ((h i).source) := by
    by_contra! h1
    have h2 : ∀ i, μ (h i).source = 0 := fun i => le_antisymm (h1 i) zero_le
    have h3 : ∀ i, μ (h i).target = 0 := fun i => by
      rw [← (h i).image_source_eq_target, (hG.iso i).measure_image _ subset_rfl (hG.iso i).source, h2]
    have h4 : (univ : Set X) ⊆ ⋃ i, ((h i).source ∪ (h i).target) := fun x _ => by
      have h5 : (G.neighborSet x).Nonempty := by
        rw [← ncard_pos (hfin x)]; have := hreg x; rw [deg] at this; omega
      obtain ⟨y, e⟩ := h5
      obtain ⟨i, ⟨h6, _⟩ | ⟨h6, h7⟩⟩ := (hG.adj_iff x y).1 e
      · exact mem_iUnion.2 ⟨i, .inl h6⟩
      · exact mem_iUnion.2 ⟨i, .inr (h7 ▸ (h i).map_source h6)⟩
    have h5 : μ univ = 0 := measure_mono_null h4 (measure_iUnion_null fun i => measure_union_null (h2 i) (h3 i))
    rw [measure_univ] at h5; exact one_ne_zero h5
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ ((h i).source ∩ c ⁻¹' {n}) := by
    refine exists_measure_pos_of_not_measure_iUnion_null ?_
    rw [← inter_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, inter_univ]; exact hi.ne'
  set I₀ := (h i).source ∩ c ⁻¹' {n} with hI₀
  have hI₀m : MeasurableSet I₀ := (hG.iso i).source.inter (hc (measurableSet_singleton n))
  have hpos : 0 < μ.real I₀ := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  -- the estimate for small sets
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ μ.real I₀ → lowest μ G * (1 - 2 * ε) ≤ d - 1 := by
    intro ε hε hε1
    obtain ⟨I, hI, hIm, hIε⟩ := exists_subset_measureReal_eq h0 hφ.injective hφ.measurable hI₀m hε.le hε1
    have hIs : I ⊆ (h i).source := fun x hx => (hI hx).1
    set J := h i '' I with hJ
    have hJm : MeasurableSet J := (hG.iso i).image I hIs hIm
    have hJε : μ.real J = ε := by rw [measureReal_def, (hG.iso i).measure_image I hIs hIm]; exact hIε
    have hadj : ∀ x ∈ I, G.Adj x (h i x) := fun x hx => (hG.adj_iff _ _).2 ⟨i, .inl ⟨hIs hx, rfl⟩⟩
    set U := I ∪ J with hU
    have hUm : MeasurableSet U := hIm.union hJm
    have hUn : ∀ x ∈ U, ∃ y ∈ U, G.Adj x y := by
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact ⟨h i x, .inr ⟨x, hx, rfl⟩, hadj x hx⟩
      · exact ⟨y, .inl hy, (hadj y hy).symm⟩
    have hUpos : 0 < μ.real U := (hIε ▸ hε : 0 < μ.real I).trans_le (measureReal_mono subset_union_left)
    have hU2 : μ.real U ≤ 2 * ε := (measureReal_union_le _ _).trans (by rw [hIε, hJε]; linarith)
    -- at most `d - 1` edges leave the union at each of its points
    have h2 : (cut μ G U Uᶜ).toReal ≤ (d - 1) * μ.real U := by
      have h3 : cut μ G U Uᶜ ≤ ((d - 1 : ℕ) : ℝ≥0∞) * μ U := by
        rw [cut, ← setLIntegral_const]
        refine setLIntegral_mono' hUm fun x hx => ?_
        obtain ⟨y, hy, e⟩ := hUn x hx
        have h4 : G.neighborSet x ∩ Uᶜ ⊆ G.neighborSet x \ {y} := fun z hz => ⟨hz.1, fun h => hz.2 (h ▸ hy)⟩
        have h5 : (G.neighborSet x \ {y}).ncard = d - 1 := by
          rw [ncard_sdiff_singleton_of_mem (show y ∈ G.neighborSet x from e)]; exact congrArg (· - 1) (hreg x)
        have h6 : (G.neighborSet x ∩ Uᶜ).encard ≤ ((d - 1 : ℕ) : ℕ∞) := by
          rw [← h5, ((hfin x).sdiff).cast_ncard_eq]; exact encard_le_encard h4
        exact_mod_cast ENat.toENNReal_le.2 h6
      have h4 := ENNReal.toReal_mono (by finiteness) h3
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub hd, Nat.cast_one] at h4
    -- the function `1_U - μ(U)`
    obtain ⟨h3, h4⟩ := integral_indicator_sub (μ := μ) hUm
    have h5 := spectralGap_lowest hR hreg (fun x => U.indicator 1 x - μ.real U)
      ((memLp_indicator_const 2 hUm.nullMeasurableSet 1 (.inr (measure_ne_top μ U))).sub (memLp_const _)) h3
    rw [lap_inner_indicator hR hreg hUm, h4, probReal_compl_eq_one_sub hUm] at h5
    have h6 : μ.real U * (lowest μ G * (1 - μ.real U)) ≤ μ.real U * (d - 1) := by linarith
    have h7 := le_of_mul_le_mul_left h6 hUpos
    have h8 := lowest_nonneg hR hreg (μ := μ)
    nlinarith
  -- let `ε` tend to zero
  by_contra! hcon
  have hl : 0 < lowest μ G := lt_of_le_of_lt (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                                 linarith) hcon
  set ε := min (μ.real I₀) ((lowest μ G - (d - 1)) / (4 * lowest μ G)) with hε
  have hε0 : 0 < ε := lt_min hpos (div_pos (by linarith) (by linarith))
  have h1 := key ε hε0 (min_le_left _ _)
  have h2 : ε * (4 * lowest μ G) ≤ lowest μ G - (d - 1) := by
    rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  nlinarith

/-- The edge measure of a product set. -/
theorem integral_edge_prod (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Integrable ((B ×ˢ C).indicator (1 : X × X → ℝ)) (edgeMeasure hG) ∧
      ∫ e, (B ×ˢ C).indicator (1 : X × X → ℝ) e ∂edgeMeasure hG = (cut μ G B C).toReal := by
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  have hν : IsFiniteMeasure (edgeMeasure hG) := by rw [edgeMeasure]; infer_instance
  refine ⟨(integrable_const (1 : ℝ)).indicator (hB.prod hC), ?_⟩
  rw [integral_indicator_one (hB.prod hC), measureReal_def, edgeMeasure, Measure.compProd_apply_prod hB hC, cut]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [nbKernel_apply, Measure.restrict_apply hC, inter_comm, Measure.count_apply ((hG.finite x).measurableSet.inter hC)]

/-- **The singletons.** Let `S` be a set of points outside `A` all of whose neighbors lie in `A`. If `m₁ ≤ 2 (d - 1)`, then
`(d + 1) μ(S) ≤ (d - 1) μ(A)`. -/
theorem singletons_le (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (h1 : highest μ G ≤ 2 * (d - 1)) {A S : Set X} (hA : MeasurableSet A)
    (hS : MeasurableSet S) (hSA : Disjoint S A) (hN : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ A) :
    ((d : ℝ) + 1) * μ.real S ≤ (d - 1) * μ.real A := by
  -- all edges at `S` lead to `A`
  have hc : cut μ G S A = d * μ S := by
    rw [cut, ← setLIntegral_const]
    refine setLIntegral_congr_fun hS fun x hx => ?_
    have h2 : G.neighborSet x ∩ A = G.neighborSet x := inter_eq_left.2 fun y hy => hN x hx y hy
    simp only [h2, encard_eq_deg hG, hreg]
  have hc' : (cut μ G S A).toReal = d * μ.real S := by rw [hc, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  obtain ⟨i1, e1⟩ := integral_edge_prod (μ := μ) hG hreg hS hA
  obtain ⟨i2, e2⟩ := integral_edge_prod (μ := μ) hG hreg hA hS
  have hf := memLp_comb (μ := μ) hS hA 1 (-1)
  have h2 : 4 * (d * μ.real S) ≤ ∫ z, lap G (comb S A 1 (-1)) z * comb S A 1 (-1) z ∂μ := by
    rw [lap_inner hG hreg hf]
    have h3 : ∫ e, (4 * (S ×ˢ A).indicator (1 : X × X → ℝ) e + 4 * (A ×ˢ S).indicator (1 : X × X → ℝ) e) ∂edgeMeasure hG ≤
        ∫ e, (comb S A 1 (-1) e.1 - comb S A 1 (-1) e.2) ^ 2 ∂edgeMeasure hG := by
      refine integral_mono ((i1.const_mul 4).add (i2.const_mul 4)) ((memLp_fst hG hreg hf).sub (memLp_snd hG hreg hf)).integrable_sq fun e => ?_
      have h4 : ∀ z, z ∈ S → z ∉ A := fun z hz => Set.disjoint_left.1 hSA hz
      obtain ⟨a, b⟩ := e
      simp only [comb]
      by_cases a1 : a ∈ S
      · have b1 := h4 _ a1
        by_cases a2 : b ∈ S
        · have b2 := h4 _ a2
          simp [a1, b1, a2, b2]
        · by_cases a3 : b ∈ A
          · simp [a1, b1, a2, a3]; norm_num
          · simp [a1, b1, a2, a3]
      · by_cases a2 : a ∈ A
        · by_cases a3 : b ∈ S
          · have b3 := h4 _ a3
            simp [a1, a2, a3, b3]; norm_num
          · by_cases a4 : b ∈ A <;> simp [a1, a2, a3, a4]
        · simp only [indicator_of_notMem a1, indicator_of_notMem a2, indicator_of_notMem (show (a, b) ∉ S ×ˢ A from fun h => a1 h.1),
            indicator_of_notMem (show (a, b) ∉ A ×ˢ S from fun h => a2 h.1)]
          nlinarith [sq_nonneg (1 * S.indicator (1 : X → ℝ) b + -1 * A.indicator (1 : X → ℝ) b)]
    rw [integral_add (i1.const_mul 4) (i2.const_mul 4), integral_const_mul, integral_const_mul, e1, e2, cut_symm hG hA hS, hc'] at h3
    linarith
  obtain ⟨e3, e4⟩ := integral_comb_sub (μ := μ) hS hA 1 (-1) hSA
  have h3 := lap_inner_le_highest hG hreg (hf.sub (memLp_const (1 * μ.real S + -1 * μ.real A))) e3
  have h3' : ∫ z, lap G (comb S A 1 (-1)) z * comb S A 1 (-1) z ∂μ ≤
      highest μ G * ∫ z, (comb S A 1 (-1) z - (1 * μ.real S + -1 * μ.real A)) ^ 2 ∂μ := by
    rw [← lap_inner_sub_const hG hreg hf (1 * μ.real S + -1 * μ.real A)]; exact h3
  have h4 : 0 ≤ ∫ z, (comb S A 1 (-1) z - (1 * μ.real S + -1 * μ.real A)) ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  have h5 := h2.trans (h3'.trans (mul_le_mul_of_nonneg_right h1 h4))
  rw [e4] at h5 h4
  -- without the mean the right side only becomes larger
  by_cases hd : (1 : ℝ) ≤ d
  · have h6 : 2 * ((d : ℝ) - 1) * (1 ^ 2 * μ.real S + (-1) ^ 2 * μ.real A - (1 * μ.real S + -1 * μ.real A) ^ 2) ≤
        2 * (d - 1) * (μ.real S + μ.real A) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 * μ.real S + -1 * μ.real A)]) (by linarith)
    linarith
  · -- degree zero: there is no such set, because `m₁ ≥ 0`
    have h7 : d = 0 := by
      have : (d : ℝ) < 1 := not_le.1 hd
      have h8 : d < 1 := by exact_mod_cast this
      omega
    subst h7
    exfalso
    have h8 : 0 ≤ highest μ G := by
      by_cases hne : (quotients μ G).Nonempty
      · obtain ⟨q, hq⟩ := hne
        exact (quotient_bounds hG hreg hq).1.trans (le_highest hG hreg hq)
      · rw [highest, not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    push_cast at h1; linarith

/-- **All odd components.** If `0 < m₀` and `m₁ ≤ 2 m₀` on a space without atoms, then the union of the finite odd components of `G - A` has at most
the measure of `A`. -/
theorem oddComps_le (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (ha : ∀ x, μ {x} = 0) (h0 : 0 < lowest μ G)
    (h1 : highest μ G ≤ 2 * lowest μ G) {A : Set X} (hA : MeasurableSet A) : μ.real (⋃₀ oddComps G A) ≤ μ.real A := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  have hfam := isFam_oddComps hG hA
  obtain ⟨𝒥, h𝒥, hJ, hJo⟩ := hfam.exists_half hφ.injective hφ.measurable ha
  set o := μ.real (⋃₀ oddComps G A) with ho
  set α := μ.real A with hα
  have hα0 : 0 ≤ α := measureReal_nonneg
  -- the other part contains the other half of the components and the rest
  have hdisj : Disjoint A (⋃₀ 𝒥) := Set.disjoint_right.2 fun x hx => notMem_of_mem_sUnion h𝒥 hx
  have hQ : μ.real (A ∪ ⋃₀ 𝒥)ᶜ = 1 - α - o / 2 := by
    rw [probReal_compl_eq_one_sub (hA.union hJ), measureReal_union hdisj hJ, hJo]; ring
  have h2 := nine_mul_le hG hreg h0 h1 hJ (hA.union hJ).compl (Set.disjoint_left.2 fun x hx hx' => hx' (.inr hx))
    fun x hx y hy e => hy (no_edge h𝒥 hx e)
  rw [hQ, hJo] at h2
  have h3 : o ≤ 1 - α := by
    have h4 : ⋃₀ oddComps G A ⊆ Aᶜ := fun x hx => notMem_of_mem_sUnion subset_rfl hx
    calc o ≤ μ.real Aᶜ := measureReal_mono h4
      _ = 1 - α := probReal_compl_eq_one_sub hA
  by_contra! hcon
  have h4 : o * (4 - 4 * α - 2 * o) ≤ α := by
    have h5 : 9 * (o / 2 * (1 - α - o / 2)) - (1 - o / 2) * (1 - (1 - α - o / 2)) = o * (4 - 4 * α - 2 * o) - α := by ring
    linarith
  have h5 : 0 ≤ (o - α) * (2 - 4 * α) := mul_nonneg (by linarith) (by linarith)
  have h6 : α * (4 - 6 * α) ≤ o * (4 - 4 * α - 2 * o) := by nlinarith
  rcases eq_or_lt_of_le hα0 with h7 | h7
  · rw [← h7] at h4 hcon h3; nlinarith
  · have h8 : α * (4 - 6 * α) ≤ α * 1 := by linarith
    have h9 := le_of_mul_le_mul_left h8 h7
    linarith

/-- **The theorem of Higgins, Spaas and Tenenbaum in the case without atoms** [HST26, Theorem 7.8]. Let `G` be a regular graph of degree `d > 0` on a
standard probability space without atoms, given by countably many Borel isomorphisms that preserve the measure. If the supremum `m₁` of the
quotients is at most twice their infimum `m₀`, then (2) holds with `c = (3 d - 1) / (3 d + 3) < 1`, and `m₀ > d / 2 > 0`. -/
theorem strictTutte_of_ratio {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 0 < d)
    (hreg : ∀ x, deg G x = d) (ha : ∀ x, μ {x} = 0) (h1 : highest μ G ≤ 2 * lowest μ G) :
    (d : ℝ) / 2 < lowest μ G ∧ StrictTutte μ G ((3 * d - 1) / (3 * d + 3)) := by
  have hR := hG.isGraph hfin
  have h2 := lt_highest hR hd hreg
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℝ) / 2 < lowest μ G := by linarith
  refine ⟨h0, fun A hA => ?_⟩
  have hl0 : 0 < lowest μ G := by linarith
  have h3 : highest μ G ≤ 2 * (d - 1) := h1.trans (by linarith [lowest_le_pred hG hfin hd hreg ha])
  -- the singletons
  let S : Set X := {x | x ∉ A ∧ ∀ y, G.Adj x y → y ∈ A}
  have hS : MeasurableSet S := by
    have h4 : S = {x | x ∉ A ∧ ∀ y, hG.toRel.r x y → G.Adj x y → y ∈ A} := by
      ext x; exact and_congr_right fun _ => ⟨fun h5 y _ e => h5 y e, fun h5 y e => h5 y (hR.rel e) e⟩
    rw [h4]
    exact (hA.mem.not.and (hG.toRel.measurable_forall (Q := fun x y => G.Adj x y → y ∈ A) measurable_id
      (hR.measurable.imp (hA.mem.comp measurable_snd)))).setOf
  have hs := singletons_le hR hreg h3 hA hS (Set.disjoint_left.2 fun x hx hx' => hx.1 hx') fun x hx y e => hx.2 y e
  have ho := oddComps_le hR hreg ha hl0 h1 hA
  -- a component has the weight `3` or more
  have hfam := isFam_oddComps hR hA
  let w : X → ℝ≥0∞ := fun x => 1 + 2 * S.indicator 1 x
  have hw : Measurable w := by
    change Measurable fun x => (1 : ℝ≥0∞) + 2 * S.indicator (1 : X → ℝ≥0∞) x
    exact Measurable.const_add ((measurable_one.indicator hS).const_mul 2) 1
  have h4 : 3 * omega μ G A ≤ ∫⁻ x in ⋃₀ oddComps G A, w x ∂μ := by
    refine hfam.mul_count_le_lintegral hw fun K hK => ?_
    obtain ⟨x, hx, hKx, hKf, hodd⟩ := id hK
    by_cases h5 : K.ncard = 1
    · obtain ⟨z, hz⟩ := ncard_eq_one.1 h5
      have h6 : z ∈ K := hz ▸ rfl
      obtain ⟨h7, h8⟩ := mem_oddComps_iff hK h6
      have h9 : z ∈ S := ⟨h7, fun y e => by
        refine (adj_comp h7 mem_comp_self e).resolve_right fun h10 => ?_
        rw [← h8, hz] at h10
        exact e.ne h10.symm⟩
      refine le_trans ?_ (le_tsum (fun y : K => w y) ⟨z, h6⟩)
      change 3 ≤ 1 + 2 * S.indicator (1 : X → ℝ≥0∞) z
      rw [indicator_of_mem h9]; norm_num
    · have h6 : 3 ≤ K.ncard := by
        have := hodd.pos; rw [Nat.odd_iff] at hodd; omega
      calc (3 : ℝ≥0∞) ≤ (K.ncard : ℝ≥0∞) := by exact_mod_cast h6
        _ = ∑' _ : K, 1 := by rw [ENNReal.tsum_set_const, mul_one, ← hKf.cast_ncard_eq]; rfl
        _ ≤ ∑' y : K, w y := tsum_le_tsum fun y => le_self_add
  have h5 : ∫⁻ x in ⋃₀ oddComps G A, w x ∂μ ≤ μ (⋃₀ oddComps G A) + 2 * μ S := by
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, lintegral_const_mul _ (measurable_one.indicator hS)]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_indicator_one hS).le
  have h6 : 3 * (omega μ G A).toReal ≤ μ.real (⋃₀ oddComps G A) + 2 * μ.real S := by
    have h7 := ENNReal.toReal_mono (by finiteness) (h4.trans h5)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h7
  have h7 : (0 : ℝ) < 3 * d + 3 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h7]
  nlinarith [mul_le_mul_of_nonneg_left ho (by linarith : (0 : ℝ) ≤ d + 1)]

end Paper10
