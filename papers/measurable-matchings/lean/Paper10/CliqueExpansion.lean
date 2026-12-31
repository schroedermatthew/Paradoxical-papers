import Paper10.Fiber
import Paper10.Regular

/-!
# Paper 10: expansion of the graph with cliques (example)

If a regular graph expands, then the graph in which every vertex is replaced by a clique expands as well (`expands_replace`). A set `A` of the new
graph fills the cliques at the vertices of a set `F`, misses the cliques at the vertices of a set `E`, and cuts the other cliques. Every clique
that is cut contributes an edge of the boundary. The edges from `F` to `E` contribute as well.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
  [IsProbabilityMeasure μ] [StandardBorelSpace X] {R : MPRel μ} {d : ℕ} {G : SimpleGraph X} {ℓ : X → X → Fin d} {port : Fin d → V}

theorem fiberMeasure_univ_prod (B : Set X) : fiberMeasure V μ (B ×ˢ (univ : Set V)) = μ B := by
  rw [fiberMeasure, Measure.prod_prod, measure_univ, mul_one]

/-- The degrees of the new graph are bounded. -/
theorem deg_replace_le (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (q : X × V) : deg (replace G ℓ ⊤ port) q ≤ Fintype.card V + d := by
  have h1 : (replace G ℓ ⊤ port).neighborSet q ⊆ Prod.mk q.1 '' univ ∪ (fun y => (y, port (ℓ y q.1))) '' G.neighborSet q.1 := by
    rintro ⟨y, v⟩ (h | h)
    · exact .inl ⟨v, mem_univ _, by rw [show q.1 = y from h.1]⟩
    · exact .inr ⟨y, h.1, by rw [show v = port (ℓ y q.1) from h.2.2]⟩
  have h2 : (G.neighborSet q.1).ncard = d := hreg q.1
  refine (ncard_le_ncard h1 (((toFinite _).image _).union ((hG.finite _).image _))).trans ((ncard_union_le _ _).trans ?_)
  refine add_le_add ((ncard_image_le (toFinite _)).trans ?_) ((ncard_image_le (hG.finite _)).trans h2.le)
  rw [ncard_univ, Nat.card_eq_fintype_card]

/-- The set of the points that have a neighbor in `B` is at most as large as the edge measure. -/
theorem measure_le_cut {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [MeasurableEq Y] {R' : MPRel ν} {K : SimpleGraph Y}
    (hK : R'.IsGraph K) {A B S : Set Y} (hB : MeasurableSet B) (hSA : S ⊆ A) (h : ∀ x ∈ S, ∃ y ∈ B, K.Adj x y) :
    ν S ≤ cut ν K A B := by
  calc ν S = ∫⁻ _ in S, 1 ∂ν := by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ x in S, ((K.neighborSet x ∩ B).encard : ℝ≥0∞) ∂ν := by
        refine setLIntegral_mono (measurable_cut_fun hK hB) fun x hx => ?_
        obtain ⟨y, hy, e⟩ := h x hx
        have h1 : (1 : ℕ∞) ≤ (K.neighborSet x ∩ B).encard := one_le_encard_iff_nonempty.2 ⟨y, e, hy⟩
        exact_mod_cast ENat.toENNReal_le.2 h1
    _ ≤ cut ν K A B := lintegral_mono_set hSA

/-- **Expansion of the graph with cliques.** -/
theorem expands_replace (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hℓ : IsLabeling G ℓ) (hport : Injective port) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h1 : Expands μ G c₀) : Expands (fiberMeasure V μ) (replace G ℓ ⊤ port) (((Fintype.card V + 2 * d) / c₀ + 2)⁻¹) := by
  classical
  intro A hA
  set G' := replace G ℓ ⊤ port with hG'
  have hG1 : (R.fiber V).IsGraph G' := isGraph_replace hG hℓ
  set C := cut (fiberMeasure V μ) G' A Aᶜ with hC
  have hsec : ∀ u : V, MeasurableSet {x | (x, u) ∈ A} := fun u => measurable_prodMk_right hA
  let F : Set X := {x | ∀ u, (x, u) ∈ A}
  let E : Set X := {x | ∀ u, (x, u) ∉ A}
  have hF : MeasurableSet F := by
    have h2 : F = ⋂ u, {x | (x, u) ∈ A} := by ext x; simp [F]
    rw [h2]; exact MeasurableSet.iInter hsec
  have hE : MeasurableSet E := by
    have h2 : E = ⋂ u, {x | (x, u) ∈ A}ᶜ := by ext x; simp [E]
    rw [h2]; exact MeasurableSet.iInter fun u => (hsec u).compl
  let M : Set X := (F ∪ E)ᶜ
  have hM : MeasurableSet M := (hF.union hE).compl
  -- the cliques that are cut
  have hMC : μ M ≤ 2 * C := by
    have h2 : fiberMeasure V μ (A ∩ M ×ˢ univ) ≤ C := by
      refine measure_le_cut hG1 hA.compl inter_subset_left ?_
      rintro ⟨x, u⟩ ⟨hu, hx, -⟩
      obtain ⟨v, hv⟩ : ∃ v, (x, v) ∉ A := by by_contra! h; exact hx (.inl h)
      exact ⟨(x, v), hv, .inl ⟨rfl, (SimpleGraph.top_adj _ _).2 fun (h : u = v) => hv (h ▸ hu)⟩⟩
    have h3 : fiberMeasure V μ (Aᶜ ∩ M ×ˢ univ) ≤ C := by
      rw [hC, cut_symm hG1 hA hA.compl]
      refine measure_le_cut hG1 hA inter_subset_left ?_
      rintro ⟨x, u⟩ ⟨hu, hx, -⟩
      obtain ⟨v, hv⟩ : ∃ v, (x, v) ∈ A := by by_contra! h; exact hx (.inr h)
      exact ⟨(x, v), hv, .inl ⟨rfl, (SimpleGraph.top_adj _ _).2 fun (h : u = v) => hu (h ▸ hv)⟩⟩
    rw [← fiberMeasure_univ_prod (V := V), ← inter_univ (M ×ˢ univ), ← union_compl_self A, inter_union_distrib_left, two_mul]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [inter_comm]; exact h2
    · rw [inter_comm]; exact h3
  -- the edges from the full to the empty cliques
  have hFE : cut μ G F E ≤ Fintype.card V * C := by
    let B : Fin d → Set X := fun i => {x | x ∈ F ∧ ∃ y, G.Adj x y ∧ y ∈ E ∧ ℓ x y = i}
    have hB : ∀ i, MeasurableSet (B i) := fun i => by
      have h2 : B i = {x | x ∈ F ∧ ∃ y, R.r x y ∧ (G.Adj x y ∧ y ∈ E ∧ ℓ x y = i)} := by
        ext x; exact and_congr_right fun _ => ⟨fun ⟨y, h3, h4⟩ => ⟨y, hG.rel h3, h3, h4⟩, fun ⟨y, _, h3⟩ => ⟨y, h3⟩⟩
      rw [h2]
      exact (hF.mem.and (R.measurable_exists (Q := fun x y => G.Adj x y ∧ y ∈ E ∧ ℓ x y = i) measurable_id
        (hG.measurable.and ((hE.mem.comp measurable_snd).and (hℓ.measurable.eq_const i))))).setOf
    have h2 : cut μ G F E = ∑ i, μ (B i) := by
      have h3 : ∀ x ∈ F, ((G.neighborSet x ∩ E).encard : ℝ≥0∞) = ∑ i, (B i).indicator (fun _ => (1 : ℝ≥0∞)) x := fun x hx => by
        have h4 : (ℓ x '' (G.neighborSet x ∩ E)) = ((Finset.univ.filter fun i => x ∈ B i : Finset (Fin d)) : Set (Fin d)) := by
          ext i
          simp only [mem_image, mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, B, hx,
            and_assoc]
        rw [← InjOn.encard_image (f := ℓ x) (s := G.neighborSet x ∩ E) fun y hy z hz h => hℓ.injOn hy.1 hz.1 h, h4, encard_coe_eq_coe_finsetCard]
        simp only [indicator_apply, Finset.sum_boole]
        rfl
      rw [cut, setLIntegral_congr_fun hF h3, lintegral_finsetSum _ fun i _ => measurable_const.indicator (hB i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_indicator (hB i), Measure.restrict_restrict (hB i), setLIntegral_const, one_mul, inter_eq_left.2 fun x (hx : x ∈ B i) => hx.1]
    have h3 : (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ i, μ (B i) ≤ C := by
      calc (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ i, μ (B i) = ∑ i, fiberMeasure V μ (B i ×ˢ {port i}) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (fiberMeasure_level _ _).symm
        _ = fiberMeasure V μ (⋃ i, B i ×ˢ {port i}) := by
            rw [measure_iUnion (fun i j hij => Set.disjoint_left.2 fun q (hq : q ∈ B i ×ˢ {port i}) (hq' : q ∈ B j ×ˢ {port j}) => hij (hport ?_))
              (fun i => (hB i).prod (measurableSet_singleton _)), tsum_fintype]
            exact (show q.2 = port i from hq.2).symm.trans hq'.2
        _ ≤ C := by
            refine measure_le_cut hG1 hA.compl (iUnion_subset ?_) ?_
            · rintro i ⟨x, u⟩ ⟨hx, -⟩; exact hx.1 u
            · rintro ⟨x, u⟩ hq
              obtain ⟨i, ⟨-, y, e, hy, h4⟩, h5⟩ := mem_iUnion.1 hq
              have h6 : u = port i := h5
              exact ⟨(y, port (ℓ y x)), hy _, .inr ⟨e, by rw [h4]; exact h6, rfl⟩⟩
    have hN : (Fintype.card V : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [h2]
    calc ∑ i, μ (B i) = Fintype.card V * ((Fintype.card V : ℝ≥0∞)⁻¹ * ∑ i, μ (B i)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ _ := by gcongr
  -- the base graph expands
  have h2 : ENNReal.ofReal c₀ * μ F * μ Fᶜ ≤ (Fintype.card V + 2 * d) * C := by
    refine (h1 F hF).trans ?_
    have h3 : cut μ G F Fᶜ ≤ cut μ G F E + cut μ G F M := by
      rw [cut, cut, cut, ← lintegral_add_left (measurable_cut_fun hG hE)]
      refine lintegral_mono fun x => ?_
      rw [← ENat.toENNReal_add]
      refine ENat.toENNReal_le.2 ((encard_le_encard ?_).trans (encard_union_le _ _))
      rintro y ⟨e, hy⟩
      by_cases hyE : y ∈ E
      · exact .inl ⟨e, hyE⟩
      · exact .inr ⟨e, fun h => h.elim hy hyE⟩
    have h4 : cut μ G F M ≤ d * (2 * C) := by
      rw [cut_symm hG hF hM]
      exact (cut_le hG (fun x => (hreg x).le) hF).trans (by gcongr)
    calc cut μ G F Fᶜ ≤ Fintype.card V * C + d * (2 * C) := h3.trans (add_le_add hFE h4)
      _ = _ := by ring
  -- the comparison in real numbers
  by_cases hCtop : C = ∞
  · rw [hCtop]; exact le_top
  have hFr : c₀ * μ.real F * μ.real Fᶜ ≤ (Fintype.card V + 2 * d) * C.toReal := by
    have h3 := ENNReal.toReal_mono (by finiteness) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀.le, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h3
    exact h3
  have hMr : μ.real M ≤ 2 * C.toReal := by
    have h3 := ENNReal.toReal_mono (by finiteness) hMC
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
  have hFEM : μ.real F + μ.real E + μ.real M = 1 := by
    have h3 : Disjoint F E := Set.disjoint_left.2 fun x hx hx' => hx' (Classical.arbitrary V) (hx _)
    rw [← measureReal_union h3 hE]; exact probReal_add_probReal_compl (hF.union hE)
  have hAr : (fiberMeasure V μ).real A ≤ μ.real F + μ.real M := by
    have h3 : A ⊆ (F ∪ M) ×ˢ univ := by
      rintro ⟨x, u⟩ hu
      refine ⟨?_, mem_univ _⟩
      by_cases hx : x ∈ F
      · exact .inl hx
      · exact .inr fun h => h.elim hx fun h => h u hu
    refine (measureReal_mono h3).trans ?_
    rw [measureReal_def, fiberMeasure_univ_prod]; exact measureReal_union_le _ _
  have hAcr : (fiberMeasure V μ).real Aᶜ ≤ μ.real E + μ.real M := by
    have h3 : Aᶜ ⊆ (E ∪ M) ×ˢ univ := by
      rintro ⟨x, u⟩ hu
      refine ⟨?_, mem_univ _⟩
      by_cases hx : x ∈ E
      · exact .inl hx
      · exact .inr fun h => h.elim (fun h => hu (h u)) hx
    refine (measureReal_mono h3).trans ?_
    rw [measureReal_def, fiberMeasure_univ_prod]; exact measureReal_union_le _ _
  have hFc : μ.real E ≤ μ.real Fᶜ := measureReal_mono fun x hx hx' => hx (Classical.arbitrary V) (hx' _)
  set K : ℝ := (Fintype.card V + 2 * d) / c₀ + 2 with hK
  have hK0 : 0 < K := by positivity
  have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have h3 : (fiberMeasure V μ).real A * (fiberMeasure V μ).real Aᶜ ≤ K * C.toReal := by
    have hf : 0 ≤ μ.real F := measureReal_nonneg
    have he : 0 ≤ μ.real E := measureReal_nonneg
    have hm : 0 ≤ μ.real M := measureReal_nonneg
    have h4 : μ.real F * μ.real E ≤ (Fintype.card V + 2 * d) / c₀ * C.toReal := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      nlinarith [mul_le_mul_of_nonneg_left hFc hf]
    calc (fiberMeasure V μ).real A * (fiberMeasure V μ).real Aᶜ ≤ (μ.real F + μ.real M) * (μ.real E + μ.real M) :=
          mul_le_mul hAr hAcr measureReal_nonneg (by positivity)
      _ = μ.real F * μ.real E + μ.real M * (μ.real F + μ.real E + μ.real M) := by ring
      _ ≤ (Fintype.card V + 2 * d) / c₀ * C.toReal + 2 * C.toReal := by rw [hFEM, mul_one]; exact add_le_add h4 hMr
      _ = K * C.toReal := by rw [hK]; ring
  rw [← ENNReal.ofReal_toReal hCtop, ← ENNReal.ofReal_toReal (measure_ne_top (fiberMeasure V μ) A),
    ← ENNReal.ofReal_toReal (measure_ne_top (fiberMeasure V μ) Aᶜ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  change K⁻¹ * (fiberMeasure V μ).real A * (fiberMeasure V μ).real Aᶜ ≤ C.toReal
  rw [mul_assoc, inv_mul_le_iff₀ hK0]; exact h3

end Paper10
