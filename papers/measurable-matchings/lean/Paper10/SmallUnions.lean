import Paper10.Spectrum

/-!
# Paper 10: small unions of odd components (proof of Proposition 11)

If a Borel set of odd components of `G - A` has positive measure and `μ` has no atoms, then there are unions of such components with
arbitrarily small positive measure (`exists_small`). If each of the components has `s` vertices and `g` outgoing edges, the edge measure
of the cut between such a union `U` and its complement is exactly `(g / s) μ(U)` (`cut_sUnion_eq`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {A : Set X}
  {𝒦 : Set (Set X)} {φ : X → ℝ} {d s g : ℕ}

/-- The odd components of `G - A` with `s` vertices and `g` outgoing edges. -/
def oddType (G : SimpleGraph X) (A : Set X) (s g : ℕ) : Set (Set X) := {K | K ∈ oddComps G A ∧ K.ncard = s ∧ (edgesOut G K).ncard = g}

theorem oddType_subset : oddType G A s g ⊆ oddComps G A := fun _ h => h.1

/-- The odd components with `s` vertices and `g` outgoing edges form a Borel set. -/
theorem measurableSet_oddType (hG : R.IsGraph G) (hA : MeasurableSet A) : MeasurableSet (⋃₀ oddType G A s g) := by
  have hfam := isFam_oddComps hG hA
  -- the size and the number of outgoing edges in terms of a point of the component
  have h1 : Measurable fun x => ({y | y ∈ comp G A x}.encard : ℝ≥0∞) :=
    R.measurable_encard measurable_id (measurable_comp hG hA) fun x y h => rel_of_mem_comp hG hA h
  have h2 : Measurable fun x => ∑' y, (comp G A x).indicator (fun y => ((G.neighborSet y ∩ (comp G A x)ᶜ).encard : ℝ≥0∞)) y := by
    refine R.measurable_tsum measurable_id (f := fun x y => (comp G A x).indicator (fun y => ((G.neighborSet y ∩ (comp G A x)ᶜ).encard :
      ℝ≥0∞)) y) ?_ fun x y h => indicator_of_notMem (fun hy => h (rel_of_mem_comp hG hA hy)) _
    have h3 : Measurable fun q : X × X => ({z | G.Adj q.2 z ∧ z ∉ comp G A q.1}.encard : ℝ≥0∞) := by
      refine R.measurable_encard measurable_snd ((hG.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).and
        ((measurable_comp hG hA).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).not) fun q z h => hG.rel h.1
    exact h3.indicator (measurable_comp hG hA).setOf
  have h4 : ⋃₀ oddType G A s g = {x | x ∈ ⋃₀ oddComps G A ∧ ({y | y ∈ comp G A x}.encard : ℝ≥0∞) = s ∧
      ∑' y, (comp G A x).indicator (fun y => ((G.neighborSet y ∩ (comp G A x)ᶜ).encard : ℝ≥0∞)) y = g} := by
    have key : ∀ x ∈ ⋃₀ oddComps G A, comp G A x ∈ oddComps G A := fun x ⟨K, hK, hx⟩ => (mem_oddComps_iff hK hx).2 ▸ hK
    have hs : ∀ x ∈ ⋃₀ oddComps G A, (({y | y ∈ comp G A x}.encard : ℝ≥0∞) = s ↔ (comp G A x).ncard = s) := fun x hx => by
      change ((comp G A x).encard : ℝ≥0∞) = s ↔ _
      rw [← (hfam.finite _ (key x hx)).cast_ncard_eq]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    have hg : ∀ x ∈ ⋃₀ oddComps G A, (∑' y, (comp G A x).indicator (fun y => ((G.neighborSet y ∩ (comp G A x)ᶜ).encard : ℝ≥0∞)) y = g ↔
        (edgesOut G (comp G A x)).ncard = g) := fun x hx => by
      rw [← tsum_subtype (comp G A x) fun y => ((G.neighborSet y ∩ (comp G A x)ᶜ).encard : ℝ≥0∞), tsum_edgesOut,
        ← (finite_edgesOut hG.finite (hfam.finite _ (key x hx))).cast_ncard_eq]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    ext x
    constructor
    · rintro ⟨K, ⟨hK, h5, h6⟩, hx⟩
      have hx' : x ∈ ⋃₀ oddComps G A := ⟨K, hK, hx⟩
      obtain ⟨-, rfl⟩ := mem_oddComps_iff hK hx
      exact ⟨hx', (hs x hx').2 h5, (hg x hx').2 h6⟩
    · rintro ⟨hx, h5, h6⟩
      exact ⟨_, ⟨key x hx, (hs x hx).1 h5, (hg x hx).1 h6⟩, mem_comp_self⟩
  rw [h4]
  exact (hfam.measurableSet_sUnion.mem.and ((h1.eq_const _).and (h2.eq_const _))).setOf

/-- **Small unions.** If `μ` has no atoms, then a Borel family whose union has positive measure has subfamilies whose unions have
arbitrarily small positive measure. -/
theorem MPRel.IsFam.exists_small [IsFiniteMeasure μ] (h : R.IsFam 𝒦) (hφ : Injective φ) (hφm : Measurable φ) (h0 : ∀ x, μ {x} = 0)
    (hpos : 0 < μ.real (⋃₀ 𝒦)) {ε : ℝ} (hε : 0 < ε) : ∃ 𝒥 ⊆ 𝒦, R.IsFam 𝒥 ∧ 0 < μ.real (⋃₀ 𝒥) ∧ μ.real (⋃₀ 𝒥) ≤ ε := by
  have h1 : ∀ n : ℕ, ∃ 𝒥 ⊆ 𝒦, R.IsFam 𝒥 ∧ μ.real (⋃₀ 𝒥) = μ.real (⋃₀ 𝒦) / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨𝒦, Subset.rfl, h, by simp⟩
    | succ n ih =>
      obtain ⟨𝒥, h2, h3, h4⟩ := ih
      obtain ⟨𝒥', h5, h6, h7⟩ := h3.exists_half hφ hφm h0
      refine ⟨𝒥', h5.trans h2, ?_, by rw [h7, h4, pow_succ, div_div]⟩
      refine ⟨fun K hK => h3.finite K (h5 hK), fun K hK => h3.nonempty K (h5 hK), h3.disjoint.subset h5, fun K hK => h3.rel K (h5 hK), ?_⟩
      have h8 : (fun q : X × X => ∃ K ∈ 𝒥', q.1 ∈ K ∧ q.2 ∈ K) = fun q => q.1 ∈ ⋃₀ 𝒥' ∧ ∃ K ∈ 𝒥, q.1 ∈ K ∧ q.2 ∈ K := by
        funext q
        refine propext ⟨fun ⟨K, hK, h8, h9⟩ => ⟨⟨K, hK, h8⟩, K, h5 hK, h8, h9⟩, fun ⟨⟨K, hK, h8⟩, L, hL, h9, h10⟩ => ?_⟩
        obtain rfl := h3.eq_of_mem (h5 hK) hL h8 h9
        exact ⟨K, hK, h8, h10⟩
      rw [h8]
      exact (h6.mem.comp measurable_fst).and h3.measurable
  obtain ⟨n, hn⟩ := exists_nat_gt (μ.real (⋃₀ 𝒦) / ε)
  obtain ⟨𝒥, h2, h3, h4⟩ := h1 n
  refine ⟨𝒥, h2, h3, by rw [h4]; positivity, ?_⟩
  rw [h4, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  have h5 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  nlinarith

/-- For components with `s` vertices and `g` outgoing edges the edge measure of the cut between their union and its complement is exactly
`g / s` times the measure of the union. -/
theorem cut_sUnion_eq [IsFiniteMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (h : R.IsFam 𝒦)
    (h𝒦 : 𝒦 ⊆ oddType G A s g) (hs : 0 < s) : (cut μ G (⋃₀ 𝒦) (⋃₀ 𝒦)ᶜ).toReal = g / s * μ.real (⋃₀ 𝒦) := by
  have h1 : cut μ G (⋃₀ 𝒦) (⋃₀ 𝒦)ᶜ ≤ g * count μ 𝒦 := by
    refine h.lintegral_le_mul_count (measurable_cut_fun hG h.measurableSet_sUnion.compl) fun K hK => ?_
    have h2 : ((edgesOut G K).encard : ℝ≥0∞) = g := by
      rw [← (finite_edgesOut hG.finite (h.finite K hK)).cast_ncard_eq, (h𝒦 hK).2.2]; rfl
    rw [← h2, ← tsum_edgesOut]
    exact tsum_le_tsum fun x => ENat.toENNReal_le.2 (encard_le_encard fun y hy => ⟨hy.1, fun hyK => hy.2 ⟨K, hK, hyK⟩⟩)
  have h2 : (g : ℝ≥0∞) * count μ 𝒦 ≤ cut μ G (⋃₀ 𝒦) (⋃₀ 𝒦)ᶜ := by
    refine h.mul_count_le_lintegral (measurable_cut_fun hG h.measurableSet_sUnion.compl) fun K hK => ?_
    have he : ((edgesOut G K).encard : ℝ≥0∞) = g := by
      rw [← (finite_edgesOut hG.finite (h.finite K hK)).cast_ncard_eq, (h𝒦 hK).2.2]; rfl
    rw [← he, ← tsum_edgesOut]
    refine tsum_le_tsum fun x => ENat.toENNReal_le.2 (encard_le_encard fun y hy => ⟨hy.1, ?_⟩)
    exact fun hyU => notMem_of_mem_sUnion (h𝒦.trans oddType_subset) hyU (mem_of_leaves (h𝒦 hK).1 x.2 hy.1 hy.2)
  have hu : μ (⋃₀ 𝒦) = s * count μ 𝒦 := by
    refine le_antisymm ?_ (h.mul_count_le hφ hφm fun K hK => (h𝒦 hK).2.1.ge)
    obtain ⟨T, hTs, hT, hT1⟩ := h.exists_transversal hφ hφm
    have hle := h.measure_sUnion_le hT (L := s) (fun K hK => (h𝒦 hK).2.1.le) (fun K hK => (hT1 K hK).exists)
    rw [h.count_eq_measure hT hTs hT1]
    rwa [inter_eq_right.2 hTs] at hle
  rw [le_antisymm h1 h2, measureReal_def, hu, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hs.ne')]

/-- The upper bound used by the Rayleigh tests. -/
theorem cut_sUnion_le [IsFiniteMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (h : R.IsFam 𝒦)
    (h𝒦 : 𝒦 ⊆ oddType G A s g) (hs : 0 < s) : (cut μ G (⋃₀ 𝒦) (⋃₀ 𝒦)ᶜ).toReal ≤ g / s * μ.real (⋃₀ 𝒦) :=
  (cut_sUnion_eq hG hφ hφm h h𝒦 hs).le

end Paper10
