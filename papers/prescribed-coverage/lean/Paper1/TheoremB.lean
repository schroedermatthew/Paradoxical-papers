import Paper1.Involutions

/-!
# Paper 1: Theorem B, simultaneous Borel matching (Section 7)

`theoremB` at the end is the statement in the paper's terms. `theoremB_of_presentation` contains the
argument of Sections 7.1, 7.2 and 7.4, starting from the Borel involutions. Steps 1 and 2 of Section 7.4 are
`IsPresentation.exists_sparse_invariant`, which is also used by the direct proof in
`Paper1/DirectProof.lean`.
-/

namespace Paper1

open Topology MeasureTheory

variable {V : Type*}

/-- **An invariant set** is a union of components (Section 1.2). -/
def IsInvariant (G : SimpleGraph V) (Y : Set V) : Prop :=
  ∃ 𝒟 : Set G.ConnectedComponent, Y = ⋃ c ∈ 𝒟, c.supp

/-- A set is invariant if it contains the neighbors of its members. -/
theorem isInvariant_iff {G : SimpleGraph V} {Y : Set V} :
    IsInvariant G Y ↔ ∀ v w, G.Adj v w → v ∈ Y → w ∈ Y := by
  constructor
  · rintro ⟨𝒟, rfl⟩ v w h hv
    obtain ⟨c, hc, hv⟩ := Set.mem_iUnion₂.1 hv
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
    rw [← hv]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm
  · intro h
    have h' : ∀ v w, G.Reachable v w → v ∈ Y → w ∈ Y := by
      rintro v w ⟨p⟩
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun hv => ih (h _ _ hadj hv)
    refine ⟨G.connectedComponentMk '' Y, Set.Subset.antisymm ?_ ?_⟩
    · intro v hv
      exact Set.mem_iUnion₂.2 ⟨_, Set.mem_image_of_mem _ hv,
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
    · intro w hw
      obtain ⟨_, ⟨v, hv, rfl⟩, hw⟩ := Set.mem_iUnion₂.1 hw
      exact h' v w (SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hw)).symm hv

/-- **The cutoffs of Section 7.4**, `t_j = max(t_0, ⌈2^(j+2) / e⌉)` for `j ≥ 1`. The sum of the losses `2 / t_j`
is at most `e / 2`. -/
theorem exists_cutoffs {e : ℝ} (he : 0 < e) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) : ∃ t : ℕ → ℕ, t 0 = t₀ ∧
    (∀ j, t j ≤ t (j + 1)) ∧ (∀ j, 1 ≤ t j) ∧
    ∀ n, ∑ j ∈ Finset.range n, 2 * ((1 : ℕ) : ℝ) / t (j + 1) ≤ e / 2 := by
  let t : ℕ → ℕ := fun j => if j = 0 then t₀ else max t₀ ⌈(2 : ℝ) ^ (j + 2) / e⌉₊
  have ht0 : t 0 = t₀ := if_pos rfl
  have hts : ∀ j, t (j + 1) = max t₀ ⌈(2 : ℝ) ^ (j + 3) / e⌉₊ := fun j =>
    if_neg (Nat.succ_ne_zero j)
  have htmono : ∀ j, t j ≤ t (j + 1) := by
    intro j
    cases j with
    | zero =>
      rw [ht0, hts]
      exact le_max_left _ _
    | succ j =>
      rw [hts, hts]
      refine max_le_max le_rfl (Nat.ceil_le_ceil ?_)
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) he.le
  have ht1 : ∀ j, 1 ≤ t j := by
    intro j
    cases j with
    | zero =>
      rw [ht0]
      exact ht₀
    | succ j =>
      rw [hts]
      exact ht₀.trans (le_max_left _ _)
  have hterm : ∀ j, 2 * ((1 : ℕ) : ℝ) / t (j + 1) ≤ e / 2 ^ (j + 2) := by
    intro j
    have h1 : (2 : ℝ) ^ (j + 3) / e ≤ t (j + 1) := by
      rw [hts]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have h2 : 0 < (2 : ℝ) ^ (j + 3) / e := by positivity
    calc 2 * ((1 : ℕ) : ℝ) / t (j + 1) ≤ 2 * ((1 : ℕ) : ℝ) / ((2 : ℝ) ^ (j + 3) / e) :=
          div_le_div_of_nonneg_left (by norm_num) h2 h1
      _ = e / 2 ^ (j + 2) := by
          rw [pow_succ (2 : ℝ) (j + 2), Nat.cast_one, div_div_eq_mul_div, mul_one,
            mul_comm ((2 : ℝ) ^ (j + 2)) 2, mul_div_mul_left _ _ (two_ne_zero)]
  have hsum : ∀ n, ∑ j ∈ Finset.range n, 2 * ((1 : ℕ) : ℝ) / t (j + 1) ≤ e / 2 := by
    have key : ∀ n, ∑ j ∈ Finset.range n, 2 * ((1 : ℕ) : ℝ) / t (j + 1) ≤
        e / 2 - e / 2 ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have h1 := hterm n
        have h2 : e / 2 ^ (n + 1) = 2 * (e / 2 ^ (n + 2)) := by
          rw [pow_succ (2 : ℝ) (n + 1), mul_comm ((2 : ℝ) ^ (n + 1)) 2, ← mul_div_assoc,
            mul_div_mul_left _ _ (two_ne_zero)]
        have h3 : e / 2 ^ (n + 1 + 1) = e / 2 ^ (n + 2) := rfl
        rw [h3]
        linarith
    intro n
    have h1 := key n
    have h2 : 0 < e / 2 ^ (n + 1) := by positivity
    linarith
  exact ⟨t, ht0, htmono, ht1, hsum⟩

/-- **Steps 1 and 2 of Section 7.4.** For any distances `s j` there are an invariant Borel set `Y` with the
prescribed properties and Borel sets `C j` that cover `Y`, such that distinct points of `C j` have distance
greater than `s j`. -/
theorem IsPresentation.exists_sparse_invariant [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {G : SimpleGraph V} {τ : ℕ → V → V} (hτ : IsPresentation G τ)
    (hlf : ∀ v, {w | G.Adj v w}.Finite) {ι : Type*} [Countable ι] (top : ι → TopologicalSpace V)
    (hP : ∀ i, @PolishSpace V (top i)) (hB : ∀ i, @BorelSpace V (top i) _) {D : Set V}
    (hD : D.Countable) (s : ℕ → ℕ) : ∃ (Y : Set V) (C : ℕ → Set V), (∀ j, MeasurableSet (C j)) ∧
      (∀ j, ∀ x ∈ C j, ∀ y ∈ C j, y ∈ ball G Set.univ {x} (s j) → y = x) ∧ Y ⊆ ⋃ j, C j ∧
      MeasurableSet Y ∧ (∀ v ∈ Y, ∀ i, τ i v ∈ Y) ∧ (∀ d ∈ D, ∀ v, G.Reachable d v → v ∈ Y) ∧
      ∀ i, Y ∈ @residual V (top i) := by
  classical
  haveI : Countable D := hD
  -- Step 1: sparse Borel covers at the distances `s j`
  choose C hCm hCcov hCsep using fun j => exists_sparse_cover hτ hlf (s j)
  -- the requests of Section 7.2: category in each topology, and the prescribed points
  obtain ⟨O, hO, hclaim⟩ := hτ.exists_invariant top hP hB D
  let P : (ι × ℕ × List ℕ) ⊕ (D × List ℕ) → Set V → Prop := fun r A =>
    Sum.elim (fun p => ¬@IsMeagre V (top p.1) (O p.1 p.2.1 ∩ word τ p.2.2 ⁻¹' A))
      (fun p => word τ p.2 p.1 ∈ A) r
  have hPmono : ∀ r A B, A ⊆ B → P r A → P r B := by
    rintro (⟨i, n, w⟩ | ⟨d, w⟩) A B hAB h
    · intro hm
      refine h ?_
      letI := top i
      exact IsMeagre.mono (Set.inter_subset_inter_right _ (Set.preimage_mono hAB)) hm
    · exact hAB h
  have hPcover : ∀ r (E : List Bool → Set V), ⋃ l, E l = Set.univ → ∃ l, P r (E l) := by
    rintro (⟨i, n, w⟩ | ⟨d, w⟩) E hE
    · by_contra hcon
      have hall : ∀ l, @IsMeagre V (top i) (O i n ∩ word τ w ⁻¹' E l) := fun l =>
        by_contra fun h => hcon ⟨l, h⟩
      have h1 : @IsMeagre V (top i) (⋃ l, O i n ∩ word τ w ⁻¹' E l) := by
        letI := top i
        exact isMeagre_iUnion hall
      have h2 : ⋃ l, O i n ∩ word τ w ⁻¹' E l = O i n := by
        rw [← Set.inter_iUnion, ← Set.preimage_iUnion, hE, Set.preimage_univ, Set.inter_univ]
      rw [h2] at h1
      exact hO i n h1
    · have h1 : word τ w d ∈ ⋃ l, E l := by
        rw [hE]
        exact Set.mem_univ _
      exact Set.mem_iUnion.1 h1
  -- Step 2: choose one sparse set for each request
  obtain ⟨k, hk⟩ := exists_meeting hPmono hPcover C hCcov
  obtain ⟨Y, hYA, hYm, hYτ, hYD, hYres⟩ := hclaim (⋃ j, C j (k j))
    (MeasurableSet.iUnion fun j => hCm j (k j)) (fun i n w => hk (Sum.inl (i, n, w)))
    fun d hd w => hk (Sum.inr (⟨d, hd⟩, w))
  exact ⟨Y, fun j => C j (k j), fun j => hCm j (k j), fun j => hCsep j (k j), hYA, hYm, hYτ, hYD, hYres⟩

/-- **Theorem B from the presentation by involutions.** The family of topologies and the set `D` of
points whose components are prescribed can be any countable ones. -/
theorem theoremB_of_presentation [MeasurableSpace V] [StandardBorelSpace V] {G : SimpleGraph V}
    {τ : ℕ → V → V} (hτ : IsPresentation G τ) (hlf : ∀ v, {w | G.Adj v w}.Finite) {e : ℝ}
    (he : 0 < e) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hT : T G e t₀) {ι : Type*} [Countable ι]
    (top : ι → TopologicalSpace V) (hP : ∀ i, @PolishSpace V (top i))
    (hB : ∀ i, @BorelSpace V (top i) _) {D : Set V} (hD : D.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ (∀ v w, G.Adj v w → v ∈ Y → w ∈ Y) ∧
      (∀ d ∈ D, ∀ v, G.Reachable d v → v ∈ Y) ∧ (∀ i, Y ∈ @residual V (top i)) ∧
      ∃ M, IsBorelPerfectMatching G Y M := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, MeasurableSet.empty, fun v => (hV.false v).elim, fun d => (hV.false d).elim,
      fun i => ?_, ∅, MeasurableSet.empty, fun v => (hV.false v).elim,
      fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
    rw [← Set.univ_eq_empty_iff.2 hV]
    exact Filter.univ_mem
  obtain ⟨t, ht0, htmono, ht1, hsum⟩ := exists_cutoffs he ht₀
  have hsum' : ∀ n, ∑ j ∈ Finset.range n, 2 / (t (j + 1) : ℝ) ≤ e / 2 := fun n => by
    simpa using hsum n
  have hnn : ∀ j, 0 ≤ 2 / (t (j + 1) : ℝ) := fun j => by positivity
  -- Steps 1 and 2, with the distances `s_j = 2 t_j`
  obtain ⟨Y, C, hCm, hCsep, hYA, hYm, hYτ, hYD, hYres⟩ :=
    hτ.exists_sparse_invariant hlf top hP hB hD fun j => 2 * t (j + 1)
  -- the auxiliary topology, in which the chosen sparse sets are clopen
  obtain ⟨tp, hcont, hsc, hT2, hbase, hclopen, hopen, hLS, hgr⟩ :=
    exists_involution_labels hτ hlf (Set.countable_range fun j => C j) (by
      rintro _ ⟨j, rfl⟩
      exact hCm j)
  letI := tp
  haveI := hsc
  haveI := hT2
  -- Step 3: Theorem C(c) for the clopen sets `C j`
  obtain ⟨U, hU, hKU, ⟨P, hPU⟩, _⟩ := theoremC_c_clopen hbase (hτ.label hcont) (fun _ _ hx => hx.1) hLS
    (e := e) t (ht1 0) (by rw [hgr, ht0]; exact hT) htmono
    (summable_of_sum_range_le hnn hsum')
    ((Real.tsum_le_of_sum_range_le hnn hsum').trans_lt (by linarith)) (fun j => C (j - 1))
    (fun j => hclopen _ ⟨j, rfl⟩) fun j x hx y hy hne => by
      rw [hgr]
      exact not_le.1 fun h => hne (hCsep j x hx y hy (mem_ball_univ_iff.2 h)).symm
  have hYU : Y ⊆ U := fun v hv => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hYA hv)
    exact hKU j hj
  -- restrict the matching to `Y` as in Section 7.3
  refine ⟨Y, hYm, ?_, hYD, hYres, hτ.exists_borelPerfectMatching hcont hopen hU hYm hYτ hYU hPU⟩
  intro v w hvw hv
  obtain ⟨_, i, rfl⟩ := (hτ.adj _ _).1 hvw
  exact hYτ v hv i

/-- **Theorem B (simultaneous Borel matching).** `G` is a locally finite Borel graph on a standard
Borel space `V` with `T(e, t₀)`, where `e > 0` and `t₀ ≥ 1`. The set `𝒯` consists of countably many
Polish topologies inducing the given Borel sets, and `𝒞` of countably many components of `G`. Then
there is an invariant Borel set `Y` that contains the components in `𝒞` and is comeager in every
topology in `𝒯`, and `G ↾ Y` has a Borel perfect matching. -/
theorem theoremB [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite)
    {e : ℝ} (he : 0 < e) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hT : T G e t₀)
    {𝒯 : Set (TopologicalSpace V)} (h𝒯 : 𝒯.Countable) (hP : ∀ t ∈ 𝒯, @PolishSpace V t)
    (hB : ∀ t ∈ 𝒯, @BorelSpace V t _) {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ IsInvariant G Y ∧ (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧
      (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧ ∃ M, IsBorelPerfectMatching G Y M := by
  obtain ⟨τ, hτ⟩ := exists_presentation hG hlf
  haveI : Countable 𝒯 := h𝒯
  obtain ⟨Y, hYm, hYi, hYD, hYr, hM⟩ := theoremB_of_presentation hτ hlf he ht₀ hT
    (fun t : 𝒯 => t.1) (fun t => hP t.1 t.2) (fun t => hB t.1 t.2)
    (h𝒞.image fun c => c.nonempty_supp.some)
  refine ⟨Y, hYm, isInvariant_iff.2 hYi, fun c hc v hv => ?_, fun t ht => ?_, hM⟩
  · refine hYD _ (Set.mem_image_of_mem _ hc) v (SimpleGraph.ConnectedComponent.exact ?_)
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 c.nonempty_supp.some_mem).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hv).symm
  · letI := t
    change Yᶜᶜ ∈ residual V
    rw [compl_compl]
    exact hYr ⟨t, ht⟩

end Paper1
