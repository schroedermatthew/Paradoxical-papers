import Paper10.Atomless
import Paper10.Coloring
import Paper10.Potential
import Paper10.SignlessBound

/-!
# Paper 10: a sparse matching (proof of Proposition 12)

A Borel maximal set `I` of vertices at pairwise distances greater than `n` has positive measure (`exists_sparse`). We select one edge at every
point of `I`. If the function that is one on the selected edges and zero on the others were of the form `B* p`, then `|p| ≥ 1 / 2` on many
points near every selected edge, and the norm of `p` would be too large for the bound for the signless Laplacian (`selected_ne_endSum`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {φ : X → ℝ} {d : ℕ}

/-- The graph that joins different points at distance at most `n`. -/
def distGraph (G : SimpleGraph X) (n : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ y ∈ ball G n x
  symm := ⟨fun _ _ h => ⟨h.1.symm, ball_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem isGraph_distGraph (hG : R.IsGraph G) (n : ℕ) : R.IsGraph (distGraph G n) where
  measurable := (measurable_fst.eq measurable_snd).not.and (measurable_ball hG)
  rel h := rel_of_mem_ball hG h.2
  finite _ := (finite_ball hG.finite).subset fun _ h => h.2

/-- **Sparse sets.** There is a Borel set of positive measure whose different points are at distance greater than `n`. -/
theorem exists_sparse [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (n : ℕ) :
    ∃ I, MeasurableSet I ∧ (∀ x ∈ I, ∀ y ∈ I, y ∈ ball G n x → x = y) ∧ 0 < μ I := by
  obtain ⟨I, hI, h1, h2⟩ := exists_maximal_independent (isGraph_distGraph hG n) hφ hφm
  refine ⟨I, hI, fun x hx y hy h => by_contra fun hne => h1 x hx y hy ⟨hne, h⟩, ?_⟩
  -- otherwise the saturation of `I` is null, but it contains every point
  by_contra h0
  have h3 : ∀ᵐ x ∂μ, x ∉ I := measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 h0))
  have h4 : ∀ᵐ _ ∂μ, False := by
    filter_upwards [R.ae_class h3] with x hx
    by_cases hxI : x ∈ I
    · exact hx x (R.refl x) hxI
    · obtain ⟨y, hy, e⟩ := h2 x hxI
      exact hx y (rel_of_mem_ball hG e.2) hy
  rw [ae_iff] at h4
  simp at h4

/-- A Borel choice of a neighbor with a given property. -/
theorem exists_neighbor_of (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) {Q : X → X → Prop}
    (hQ : Measurable fun q : X × X => Q q.1 q.2) (hne : ∀ x, ∃ y, G.Adj x y ∧ Q x y) :
    ∃ w : X → X, Measurable w ∧ ∀ x, G.Adj x (w x) ∧ Q x (w x) := by
  have h1 : ∀ x, ∃ y, (G.Adj x y ∧ Q x y) ∧ ∀ z, G.Adj x z ∧ Q x z → φ y ≤ φ z := fun x => by
    have hfin : {y | G.Adj x y ∧ Q x y}.Finite := (hG.finite x).subset fun y h => h.1
    obtain ⟨y, hy, h⟩ := hfin.exists_minimalFor φ _ (hne x)
    exact ⟨y, hy, fun z hz => (le_total (φ y) (φ z)).elim id fun h' => h hz h'⟩
  choose w hw hmin using h1
  refine ⟨w, R.measurable_of_graph (fun x => hG.rel (hw x).1) ?_, hw⟩
  have h2 : (fun q : X × X => w q.1 = q.2) = fun q => (G.Adj q.1 q.2 ∧ Q q.1 q.2) ∧
      ∀ z, R.r q.1 z → G.Adj q.1 z ∧ Q q.1 z → φ q.2 ≤ φ z := by
    funext q
    refine propext ⟨fun h => h ▸ ⟨hw q.1, fun z _ hz => hmin q.1 z hz⟩, fun ⟨h3, h4⟩ => hφ (le_antisymm (hmin q.1 _ h3) ?_)⟩
    exact h4 _ (hG.rel (hw q.1).1) (hw q.1)
  rw [h2]
  have h3 := hG.measurable.and hQ
  refine h3.and (R.measurable_forall measurable_fst (Q := fun q z => G.Adj q.1 z ∧ Q q.1 z → φ q.2 ≤ φ z) ?_)
  exact (h3.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).imp
    (measurableSet_le (hφm.comp (measurable_snd.comp measurable_fst)) (hφm.comp measurable_snd)).mem

/-- A Borel choice of a neighbor. -/
theorem exists_neighbor (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hne : ∀ x, (G.neighborSet x).Nonempty) :
    ∃ w : X → X, Measurable w ∧ ∀ x, G.Adj x (w x) := by
  obtain ⟨w, hw, h⟩ := exists_neighbor_of (Q := fun _ _ => True) hG hφ hφm measurable_const fun x => (hne x).imp fun _ h => ⟨h, trivial⟩
  exact ⟨w, hw, fun x => (h x).1⟩

/-- The selected edges: the edge from `x` to `w x` for every `x` in `I`, in both directions. -/
def Selected (I : Set X) (w : X → X) (x y : X) : Prop := (x ∈ I ∧ w x = y) ∨ (y ∈ I ∧ w y = x)

open Classical in
/-- The indicator function of the selected edges. -/
noncomputable def selInd (I : Set X) (w : X → X) (e : X × X) : ℝ := if Selected I w e.1 e.2 then 1 else 0

variable {I : Set X} {w : X → X}

omit [MeasurableSpace X] [MeasurableEq X] in
theorem selInd_swap (e : X × X) : selInd I w e.swap = selInd I w e := by
  classical rw [selInd, selInd]; exact ite_congr (propext or_comm) (fun _ => rfl) fun _ => rfl

theorem measurable_selected (hI : MeasurableSet I) (hw : Measurable w) : Measurable fun q : X × X => Selected I w q.1 q.2 :=
  ((hI.mem.comp measurable_fst).and ((hw.comp measurable_fst).eq measurable_snd)).or
    ((hI.mem.comp measurable_snd).and ((hw.comp measurable_snd).eq measurable_fst))

theorem measurable_selInd (hI : MeasurableSet I) (hw : Measurable w) : Measurable (selInd I w) := by
  classical exact Measurable.ite (measurable_selected hI hw).setOf measurable_const measurable_const

/-- The square of the norm of the indicator function of the selected edges is at most `μ(I)`. -/
theorem integral_selInd_le [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hI : MeasurableSet I) (hw : Measurable w) :
    (∫ e, selInd I w e ^ 2 ∂edgeMeasure hG) / 2 ≤ μ.real I := by
  classical
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  have hν : IsFiniteMeasure (edgeMeasure hG) := by rw [edgeMeasure]; infer_instance
  let E : Set (X × X) := {e | e.1 ∈ I ∧ w e.1 = e.2}
  have hE : MeasurableSet E := ((hI.mem.comp measurable_fst).and ((hw.comp measurable_fst).eq measurable_snd)).setOf
  have h1 : ∀ e, selInd I w e ^ 2 = (E ∪ Prod.swap ⁻¹' E).indicator 1 e := fun e => by
    have h2 : e ∈ E ∪ Prod.swap ⁻¹' E ↔ Selected I w e.1 e.2 := Iff.rfl
    by_cases h : Selected I w e.1 e.2
    · rw [indicator_of_mem (h2.2 h), selInd, ite_eq_left h]; norm_num
    · rw [indicator_of_notMem (mt h2.1 h), selInd, ite_eq_right h]; norm_num
  have h2 : edgeMeasure hG E ≤ μ I := by
    rw [← lintegral_indicator_one hE, lintegral_edge hG hreg (measurable_one.indicator hE), ← lintegral_indicator_one hI]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, Pi.one_apply]
      rw [tsum_subtype (G.neighborSet x) fun y => E.indicator (1 : X × X → ℝ≥0∞) (x, y)]
      refine (tsum_le_tsum fun y => ?_).trans (le_of_eq (tsum_ite_eq (w x) fun _ => (1 : ℝ≥0∞)))
      by_cases h3 : y = w x
      · rw [ite_eq_left h3]
        exact (indicator_le_self _ _ _).trans (indicator_le_self (s := E) (f := (1 : X × X → ℝ≥0∞)) (x, y))
      · rw [ite_eq_right h3]
        have h4 : (G.neighborSet x).indicator (fun y => E.indicator (1 : X × X → ℝ≥0∞) (x, y)) y ≤ E.indicator 1 (x, y) :=
          indicator_le_self _ _ _
        rwa [indicator_of_notMem fun h : (x, y) ∈ E => h3 h.2.symm] at h4
    · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, tsum_eq_zero_iff]
      exact fun y => indicator_of_notMem (fun h : (x, (y : X)) ∈ E => hx h.1) _
  have h3 : edgeMeasure hG (Prod.swap ⁻¹' E) = edgeMeasure hG E := (measurePreserving_swap hG hreg).measure_preimage hE.nullMeasurableSet
  have h4 : (edgeMeasure hG).real (E ∪ Prod.swap ⁻¹' E) ≤ μ.real I + μ.real I := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact ENNReal.toReal_mono (measure_ne_top μ I) h2
    · rw [measureReal_def, h3]; exact ENNReal.toReal_mono (measure_ne_top μ I) h2
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_indicator_one (hE.union (_root_.measurable_swap hE))]
  linarith

end Paper10
