import Paper4.Core

/-!
# Paper 4: the volume inequality (Section 3, Lemma 2)

Finitely many isometries `c i` of a metric space `X` preserve a finite measure positive on
nonempty open subsets of each domain. The motion `c i` gives an edge
from each point `x` of the open set `D i` to `c i x`. Disjoint open sets `M (i, true)` and `M (i, false)` mark
starts and ends of edges, and the edges with a mark are dense. Then the volumes of the sets `D i` add up to at
most the volume of `X`.

The proof removes the points with at most one edge again and again. If the inequality fails, some point of the
remaining core has three edges in the core. Two of them can be continued to walks that never turn back, and all
walks can be moved in parallel to the points of a small open set `V`. On these walks the marks always point back.
So the points on the walks from `V` have only one predecessor. But every one of them has a successor, and those
in `V` have two. This is impossible in a finite volume.
-/

namespace Paper4

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Two facts about open sets -/

section Open

variable {X : Type*} [TopologicalSpace X] {W A B : Set X}

/-- An open set in the closure of `A ∪ B` that does not meet `A` lies in the closure of `B`. -/
theorem subset_closure_of_disjoint (hW : IsOpen W) (h : W ⊆ closure (A ∪ B)) (hA : Disjoint W A) :
    W ⊆ closure B := by
  rw [closure_union] at h
  exact fun x hx => (h hx).resolve_left fun h' => (hA.closure_right hW).le_bot ⟨hx, h'⟩

/-- A nonempty open set does not lie in the closures of two disjoint open sets. -/
theorem eq_empty_of_subset_closures (hW : IsOpen W) (hA : IsOpen A) (hAB : Disjoint A B)
    (h1 : W ⊆ closure A) (h2 : W ⊆ closure B) : W = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h
  obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.1 (h1 hx) W hW hx
  obtain ⟨z, ⟨_, hzA⟩, hzB⟩ := mem_closure_iff.1 (h2 hyW) (W ∩ A) (hW.inter hA) ⟨hyW, hyA⟩
  exact hAB.le_bot ⟨hzA, hzB⟩

end Open

/-! ### Room inside an open set -/

section Margin

variable {X : Type*} [PseudoMetricSpace X]

/-- The points whose ball of radius `δ` lies in `U`. -/
def margin (δ : ℝ) (U : Set X) : Set X := {x | Metric.ball x δ ⊆ U}

theorem isClosed_margin (δ : ℝ) (U : Set X) : IsClosed (margin δ U) := by
  refine isClosed_of_closure_subset fun x hx y hy => ?_
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hx (δ - dist y x) (sub_pos.2 hy)
  refine hz (Metric.mem_ball.2 ((dist_triangle y x z).trans_lt ?_))
  linarith

theorem margin_mono {δ δ' : ℝ} (h : δ ≤ δ') (U : Set X) : margin δ' U ⊆ margin δ U :=
  fun _ hx => (Metric.ball_subset_ball h).trans hx

theorem iUnion_margin {U : Set X} (hU : IsOpen U) : ⋃ n : ℕ, margin (1 / ((n : ℝ) + 1)) U = U := by
  refine Subset.antisymm (iUnion_subset fun n x hx => hx (Metric.mem_ball_self (by positivity))) fun x hx => ?_
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.2 ⟨n, (Metric.ball_subset_ball hn.le).trans h⟩

theorem mem_margin_of_isometry (e : X ≃ᵢ X) {δ : ℝ} {U U' : Set X} (h : ∀ x, x ∈ U → e x ∈ U') {x : X}
    (hx : x ∈ margin δ U) : e x ∈ margin δ U' := by
  intro y hy
  have h1 : e.symm y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, ← e.dist_eq, e.apply_symm_apply]
    exact hy
  have h2 := h _ (hx h1)
  rwa [e.apply_symm_apply] at h2

end Margin

/-! ### Letters -/

section Letters

variable {I X : Type*} [PseudoMetricSpace X]

/-- The motion of a letter: `c i` for `(i, true)`, and its inverse for `(i, false)`. -/
def letter (c : I → X ≃ᵢ X) (t : I × Bool) : X ≃ᵢ X := cond t.2 (c t.1) (c t.1).symm

/-- The opposite letter. -/
def opp (t : I × Bool) : I × Bool := (t.1, !t.2)

/-- The points from which a letter leads along an edge: `D i` for `(i, true)`, and `c i (D i)` for `(i, false)`. -/
def letterDom (c : I → X ≃ᵢ X) (D : I → Set X) (t : I × Bool) : Set X :=
  cond t.2 (D t.1) ((c t.1).symm ⁻¹' D t.1)

variable (c : I → X ≃ᵢ X) (D : I → Set X)

theorem opp_opp (t : I × Bool) : opp (opp t) = t := by simp [opp]

theorem letter_opp (t : I × Bool) (x : X) : letter c (opp t) (letter c t x) = x := by
  obtain ⟨i, _ | _⟩ := t
  · exact (c i).apply_symm_apply x
  · exact (c i).symm_apply_apply x

theorem letter_mem (t : I × Bool) (x : X) (hx : x ∈ letterDom c D t) : letter c t x ∈ letterDom c D (opp t) := by
  obtain ⟨i, _ | _⟩ := t
  · exact hx
  · change (c i).symm (c i x) ∈ D i
    rw [(c i).symm_apply_apply]
    exact hx

theorem isGraph_margin (δ : ℝ) :
    IsGraph (fun t x => letter c t x) opp fun t => margin δ (letterDom c D t) :=
  ⟨opp_opp, letter_opp c, fun t _ hx => mem_margin_of_isometry (letter c t) (letter_mem c D t) hx⟩

variable {c D}

theorem isOpen_letterDom (hD : ∀ i, IsOpen (D i)) (t : I × Bool) : IsOpen (letterDom c D t) := by
  obtain ⟨i, _ | _⟩ := t
  · exact (hD i).preimage (c i).symm.continuous
  · exact hD i

/-- The hypothesis on the marks, for all letters. -/
theorem letterDom_subset {M : I × Bool → Set X}
    (h : ∀ i, D i ⊆ closure (M (i, true) ∪ c i ⁻¹' M (i, false))) (t : I × Bool) :
    letterDom c D t ⊆ closure (M t ∪ letter c t ⁻¹' M (opp t)) := by
  obtain ⟨i, _ | _⟩ := t
  · intro x hx
    have h1 : (c i).symm x ∈ (c i).toHomeomorph ⁻¹' closure ((c i).symm ⁻¹' (M (i, true)) ∪ M (i, false)) := by
      rw [(c i).toHomeomorph.preimage_closure, preimage_union]
      have h2 : (c i).toHomeomorph ⁻¹' ((c i).symm ⁻¹' M (i, true)) = M (i, true) := by
        ext y
        change (c i).symm (c i y) ∈ M (i, true) ↔ _
        rw [(c i).symm_apply_apply]
      rw [h2]
      exact h i hx
    change c i ((c i).symm x) ∈ closure ((c i).symm ⁻¹' M (i, true) ∪ M (i, false)) at h1
    rw [(c i).apply_symm_apply, union_comm] at h1
    exact h1
  · exact h i

section Measure

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem measurePreserving_letter (hc : ∀ i, MeasurePreserving (c i) μ μ) (t : I × Bool) :
    MeasurePreserving (letter c t) μ μ := by
  obtain ⟨i, _ | _⟩ := t
  · exact MeasurePreserving.symm (c i).toHomeomorph.toMeasurableEquiv (hc i)
  · exact hc i

theorem measure_image_of_measurePreserving {e : X ≃ᵢ X} (he : MeasurePreserving e μ μ) {A : Set X} (hA : IsOpen A) :
    μ (e '' A) = μ A := by
  have h1 : IsOpen (e '' A) := e.toHomeomorph.isOpenMap A hA
  have h2 := he.measure_preimage h1.measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ e.injective] at h2
  exact h2.symm

end Measure

end Letters

/-! ### Walks that never turn back -/

/-- The motions that occur on the walks from `x₀`. `Reach g opp N x₀ F h t` says that some walk leads to the
point `h x₀` and goes on with the letter `t`. The first letter belongs to `F`. Every later letter belongs to `N`
at the point where the walk has arrived, and it is not the opposite of the letter before. -/
inductive Reach {L X : Type*} [PseudoMetricSpace X] (g : L → X ≃ᵢ X) (opp : L → L) (N : X → Set L) (x₀ : X)
    (F : Set L) : X ≃ᵢ X → L → Prop
  | start {t : L} (ht : t ∈ F) : Reach g opp N x₀ F (IsometryEquiv.refl X) t
  | step {h : X ≃ᵢ X} {t u : L} (hh : Reach g opp N x₀ F h t) (hu : u ∈ N (g t (h x₀))) (hne : u ≠ opp t) :
      Reach g opp N x₀ F (h.trans (g t)) u

/-- **The volume inequality for open marks.** Let the isometries `c i` preserve a finite measure `μ`, and let the
nonempty open subsets of the open sets `D i` have positive measure. Suppose that the open sets `M t` are pairwise
disjoint, and that in every `D i` the points `x` with `x ∈ M (i, true)` or `c i x ∈ M (i, false)` are dense. Then
the measures of the sets `D i` add up to at most the measure of the whole space. -/
theorem volume_le_of_marks {I X : Type*} [Fintype I] [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {c : I → X ≃ᵢ X} (hc : ∀ i, MeasurePreserving (c i) μ μ) {D : I → Set X}
    (hD : ∀ i, IsOpen (D i)) (hpos : ∀ i, ∀ O ⊆ D i, IsOpen O → O.Nonempty → μ O ≠ 0) {M : I × Bool → Set X}
    (hM : ∀ t, IsOpen (M t)) (hdis : ∀ t u, t ≠ u → Disjoint (M t) (M u))
    (hdense : ∀ i, D i ⊆ closure (M (i, true) ∪ c i ⁻¹' M (i, false))) : ∑ i, μ (D i) ≤ μ univ := by
  classical
  by_contra! hlt
  set g : I × Bool → X ≃ᵢ X := letter c with hg
  set E : I × Bool → Set X := letterDom c D with hE
  have hEo : ∀ t, IsOpen (E t) := isOpen_letterDom hD
  have hgm : ∀ t, MeasurePreserving (g t) μ μ := measurePreserving_letter hc
  have himage : ∀ t {A : Set X}, IsOpen A → IsOpen (g t '' A) := fun t A hA => (g t).toHomeomorph.isOpenMap A hA
  -- the inequality still fails if all edges need some room
  have h1 : 2 * μ univ < ∑ t, μ (E t) := by
    have h2 : ∀ i, μ (E (i, false)) = μ (D i) := fun i =>
      (hgm (i, false)).measure_preimage (hD i).measurableSet.nullMeasurableSet
    have h3 : ∀ i, μ (E (i, true)) = μ (D i) := fun i => rfl
    have h4 : ∑ t, μ (E t) = 2 * ∑ i, μ (D i) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, h2, h3]
      rw [Finset.sum_add_distrib, two_mul]
    rw [h4, two_mul, two_mul]
    exact ENNReal.add_lt_add hlt hlt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * μ univ < ∑ t, μ (margin (1 / ((n : ℝ) + 1)) (E t)) := by
    have h2 : Tendsto (fun n : ℕ => ∑ t, μ (margin (1 / ((n : ℝ) + 1)) (E t))) atTop (𝓝 (∑ t, μ (E t))) := by
      refine tendsto_finsetSum _ fun t _ => ?_
      have h3 := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n : ℕ => margin (1 / ((n : ℝ) + 1)) (E t))
        fun n k hnk => margin_mono (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hnk)) _
      rwa [iUnion_margin (hEo t)] at h3
    exact (h2.eventually (lt_mem_nhds h1)).exists
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ'
  have hδ : 0 < δ := by positivity
  -- a point of the core with three edges in the core
  obtain ⟨x₀, hx₀, h3⟩ := exists_core (isGraph_margin c D δ) (fun t => (isClosed_margin δ _).measurableSet) hgm hn
  set A := core (fun t x => g t x) (fun t => margin δ (E t)) with hA
  set N : X → Set (I × Bool) := links (fun t x => g t x) (fun t => margin δ (E t)) A with hN
  -- a small open set on which all points have the same mark, or none
  obtain ⟨V, s, hVo, hVne, hVδ, hs⟩ : ∃ (V : Set X) (s : Option (I × Bool)), IsOpen V ∧ V.Nonempty ∧
      V ⊆ Metric.ball x₀ δ ∧ ∀ x ∈ V, ∀ t, x ∈ M t → s = some t := by
    by_cases h : ∃ t, (M t ∩ Metric.ball x₀ δ).Nonempty
    · obtain ⟨t, ht⟩ := h
      refine ⟨_, some t, (hM t).inter Metric.isOpen_ball, ht, inter_subset_right, fun x hx u hu => ?_⟩
      by_contra h'
      exact (hdis t u fun e => h' (by rw [e])).le_bot ⟨hx.1, hu⟩
    · push Not at h
      refine ⟨_, none, Metric.isOpen_ball, ⟨x₀, Metric.mem_ball_self hδ⟩, Subset.rfl, fun x hx u hu => ?_⟩
      exact absurd (h u) (nonempty_iff_ne_empty.1 ⟨x, hu, hx⟩)
  -- two of the three letters are not this mark
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ {t | t ∈ N x₀ ∧ s ≠ some t}, ∃ b ∈ {t | t ∈ N x₀ ∧ s ≠ some t}, a ≠ b := by
    refine (one_lt_ncard (toFinite _)).1 ?_
    rcases s with _ | u
    · have h4 : {t | t ∈ N x₀ ∧ (none : Option (I × Bool)) ≠ some t} = N x₀ := by
        ext t
        simp
      rw [h4]
      omega
    · have h4 : {t | t ∈ N x₀ ∧ some u ≠ some t} = N x₀ \ {u} := by
        ext t
        simp [eq_comm]
      rw [h4]
      have h5 := pred_ncard_le_ncard_diff_singleton (N x₀) u
      omega
  let R := Reach g opp N x₀ {a, b}
  have r1 : ∀ h t, R h t → h x₀ ∈ A ∧ t ∈ N (h x₀) := by
    intro h t hr
    induction hr with
    | start ht =>
      refine ⟨hx₀, ?_⟩
      rcases ht with rfl | rfl
      exacts [ha.1, hb.1]
    | step hh hu hne ih => exact ⟨ih.2.2, hu⟩
  -- the walks can be moved in parallel to every point of `V`
  have r2 : ∀ h t, R h t → ∀ x ∈ V, h x ∈ E t := by
    intro h t hr x hx
    refine (r1 h t hr).2.1 ?_
    rw [Metric.mem_ball, h.dist_eq]
    exact hVδ hx
  -- on these walks the marks point back
  have r3 : ∀ h t, R h t → g t '' (h '' V) ⊆ closure (M (opp t)) := by
    have key : ∀ (h : X ≃ᵢ X) t, (∀ x ∈ V, h x ∈ E t) → Disjoint (h '' V) (M t) →
        g t '' (h '' V) ⊆ closure (M (opp t)) := by
      intro h t h1 h2
      have h3 : h '' V ⊆ closure (g t ⁻¹' M (opp t)) := by
        refine subset_closure_of_disjoint (h.toHomeomorph.isOpenMap V hVo) ?_ h2
        rintro _ ⟨x, hx, rfl⟩
        exact letterDom_subset hdense t (h1 x hx)
      rintro _ ⟨y, hy, rfl⟩
      have h4 := h3 hy
      have h5 : (g t).toHomeomorph ⁻¹' closure (M (opp t)) = closure (g t ⁻¹' M (opp t)) :=
        (g t).toHomeomorph.preimage_closure _
      rw [← h5] at h4
      exact h4
    intro h t hr
    induction hr with
    | @start t ht =>
      refine key _ _ (r2 _ _ (Reach.start ht)) (disjoint_left.2 ?_)
      rintro _ ⟨x, hx, rfl⟩ hxt
      have h6 := hs x hx t hxt
      rcases ht with rfl | rfl
      exacts [ha.2 h6, hb.2 h6]
    | @step h t u hh hu hne ih =>
      refine key _ _ (r2 _ _ (Reach.step hh hu hne)) ?_
      have h6 : (h.trans (g t)) '' V = g t '' (h '' V) := by
        rw [image_image]
        rfl
      rw [h6]
      exact ((hdis _ _ hne.symm).closure_left (hM u)).mono_left ih
  -- the points from which a walk goes on with the letter `t`
  let C : I × Bool → Set X := fun t => ⋃ h : {h : X ≃ᵢ X // R h t}, h.1 '' V
  have hCo : ∀ t, IsOpen (C t) := fun t => isOpen_iUnion fun h => h.1.toHomeomorph.isOpenMap V hVo
  let Y := ⋃ t, C t
  have c1 : ∀ t, g t '' C t ⊆ closure (M (opp t)) := by
    rintro t _ ⟨x, hx, rfl⟩
    obtain ⟨⟨h, hr⟩, hx⟩ := mem_iUnion.1 hx
    exact r3 h t hr ⟨x, hx, rfl⟩
  -- every walk goes on
  have c2 : ∀ t, g t '' C t ⊆ Y := by
    rintro t _ ⟨_, hx, rfl⟩
    obtain ⟨⟨h, hr⟩, x, hxV, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ N (g t (h x₀)), u ≠ opp t := by
      obtain ⟨u, hu, v, hv, huv⟩ := (one_lt_ncard (toFinite _)).1 (two_le_links_core (r1 h t hr).2.2)
      by_cases h7 : u = opp t
      · exact ⟨v, hv, fun h8 => huv (h7.trans h8.symm)⟩
      · exact ⟨u, hu, h7⟩
    exact mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨_, Reach.step hr hu hne⟩, x, hxV, rfl⟩⟩
  -- no point has two predecessors
  have c3 : Pairwise (Function.onFun Disjoint fun t => g t '' C t) := by
    intro t u htu
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    refine eq_empty_of_subset_closures ((himage t (hCo t)).inter (himage u (hCo u))) (hM (opp t))
      (hdis (opp t) (opp u) fun h => htu ?_) (inter_subset_left.trans (c1 t)) (inter_subset_right.trans (c1 u))
    rw [← opp_opp t, h, opp_opp]
  have c4 : ∑ t, μ (C t) ≤ μ Y :=
    calc ∑ t, μ (C t) = ∑ t, μ (g t '' C t) :=
          Finset.sum_congr rfl fun t _ => (measure_image_of_measurePreserving (hgm t) (hCo t)).symm
      _ = μ (⋃ t, g t '' C t) := by
          rw [measure_iUnion c3 fun t => (himage t (hCo t)).measurableSet, tsum_fintype]
      _ ≤ μ Y := measure_mono (iUnion_subset c2)
  -- the points of `V` have two successors
  have c5 : μ Y + μ V ≤ ∑ t, μ (C t) := by
    have hVa : V ⊆ C a := fun x hx => mem_iUnion.2 ⟨⟨_, Reach.start (Or.inl rfl)⟩, x, hx, rfl⟩
    have hVb : V ⊆ C b := fun x hx => mem_iUnion.2 ⟨⟨_, Reach.start (Or.inr rfl)⟩, x, hx, rfl⟩
    have h6 : Y ⊆ (C a \ V) ∪ ⋃ t ∈ Finset.univ.erase a, C t := by
      intro x hx
      obtain ⟨t, ht⟩ := mem_iUnion.1 hx
      by_cases h7 : x ∈ V
      · exact Or.inr (mem_iUnion₂.2 ⟨b, Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩, hVb h7⟩)
      · by_cases h8 : t = a
        · subst h8
          exact Or.inl ⟨ht, h7⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨t, Finset.mem_erase.2 ⟨h8, Finset.mem_univ _⟩, ht⟩)
    have h7 : μ (C a) = μ V + μ (C a \ V) := by
      have h8 := measure_inter_add_diff (μ := μ) (C a) hVo.measurableSet
      rwa [inter_eq_self_of_subset_right hVa, eq_comm] at h8
    calc μ Y + μ V ≤ (μ (C a \ V) + ∑ t ∈ Finset.univ.erase a, μ (C t)) + μ V :=
          add_le_add ((measure_mono h6).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le _ _)))) le_rfl
      _ = ∑ t, μ (C t) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h7]
          ring
  -- so `V` has no volume, although it is open
  have h4 : μ V = 0 := by
    by_contra h5
    exact absurd (c5.trans c4) (not_le.2 (ENNReal.lt_add_right (measure_ne_top _ _) h5))
  have h5 : V ⊆ E a := hVδ.trans ha.1.1
  obtain ⟨i, _ | _⟩ := a
  · refine hpos i ((g (i, false)) '' V) ?_ (himage _ hVo) (hVne.image _) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h5 hx
    · rw [measure_image_of_measurePreserving (hgm _) hVo, h4]
  · exact hpos i V h5 hVo hVne h4

end Paper4
