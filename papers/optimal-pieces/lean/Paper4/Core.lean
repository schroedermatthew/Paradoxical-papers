import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Paper 4: the core of a graph with too many edges (Section 3)

The graph has the vertex set `X` and finitely many letters. The letter `t` leads from every point `x` of `D t`
to `g t x`, and the opposite letter `bar t` leads back. So an edge is seen from both of its ends, and the letters
at a point count its degree. We remove the points of degree at most one again and again. The remaining set is
the core. If the average degree is greater than two, the core has a point of degree at least three, and all of its
points have degree at least two.
-/

namespace Paper4

open MeasureTheory Set Filter Topology
open scoped ENNReal

section Multiplicity

variable {X L : Type*} [MeasurableSpace X] [Fintype L] {μ : Measure X}

/-- If every point of `A` lies in at most `k` of the sets `s t`, and these sets are contained in `A`, then the
sum of their volumes is at most `k μ(A)`. -/
theorem sum_measure_le_mul {s : L → Set X} (hs : ∀ t, MeasurableSet (s t)) {A : Set X} (hA : MeasurableSet A)
    (hsub : ∀ t, s t ⊆ A) (k : ℕ) (h : ∀ x ∈ A, {t | x ∈ s t}.ncard ≤ k) : ∑ t, μ (s t) ≤ k * μ A := by
  classical
  calc ∑ t, μ (s t) = ∑ t, ∫⁻ x, (s t).indicator 1 x ∂μ :=
        Finset.sum_congr rfl fun t _ => (lintegral_indicator_one (hs t)).symm
    _ = ∫⁻ x, ∑ t, (s t).indicator 1 x ∂μ :=
        (lintegral_finsetSum _ fun t _ => measurable_one.indicator (hs t)).symm
    _ ≤ ∫⁻ x, A.indicator (fun _ => (k : ℝ≥0∞)) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          have h1 : ∑ t, (s t).indicator (1 : X → ℝ≥0∞) x = ({t | x ∈ s t}.ncard : ℝ≥0∞) := by
            rw [ncard_eq_toFinset_card', Finset.card_eq_sum_ones, Nat.cast_sum]
            simp only [indicator_apply, Pi.one_apply, Nat.cast_one, ← Finset.sum_filter]
            congr 1
            ext t
            simp
          rw [h1]
          exact_mod_cast h x hx
        · rw [indicator_of_notMem hx]
          exact (Finset.sum_eq_zero fun t _ => indicator_of_notMem (fun h' => hx (hsub t h')) _).le
    _ = k * μ A := lintegral_indicator_const hA _

end Multiplicity

variable {X L : Type*}

/-- **The letters of a graph.** The letter `t` leads from the points `x` of `D t` to `g t x`, and the letter
`bar t` leads back along the same edge. -/
structure IsGraph (g : L → X → X) (bar : L → L) (D : L → Set X) : Prop where
  bar_bar : ∀ t, bar (bar t) = t
  back : ∀ t x, g (bar t) (g t x) = x
  mem : ∀ t, ∀ x ∈ D t, g t x ∈ D (bar t)

/-- The letters that lead from `x` along an edge to a point of `A`. -/
def links (g : L → X → X) (D : L → Set X) (A : Set X) (x : X) : Set L := {t | x ∈ D t ∧ g t x ∈ A}

/-- One step of the removal: only the points with at least two edges to other points of `A` remain. -/
def prune (g : L → X → X) (D : L → Set X) (A : Set X) : Set X := {x ∈ A | 2 ≤ (links g D A x).ncard}

/-- The sets that remain after `n` steps. -/
def pruned (g : L → X → X) (D : L → Set X) : ℕ → Set X
  | 0 => univ
  | n + 1 => prune g D (pruned g D n)

/-- **The core**: the points that are never removed. -/
def core (g : L → X → X) (D : L → Set X) : Set X := ⋂ n, pruned g D n

variable {g : L → X → X} {bar : L → L} {D : L → Set X}

theorem prune_subset (A : Set X) : prune g D A ⊆ A := fun _ h => h.1

theorem antitone_pruned : Antitone (pruned g D) := antitone_nat_of_succ_le fun _ => prune_subset _

/-- **Every point of the core has at least two edges inside the core.** -/
theorem two_le_links_core [Finite L] {x : X} (hx : x ∈ core g D) : 2 ≤ (links g D (core g D) x).ncard := by
  classical
  haveI := Fintype.ofFinite L
  -- after finitely many steps no letter at `x` leads outside the core
  have h1 : ∀ t : L, ∃ n, g t x ∈ pruned g D n → g t x ∈ core g D := by
    intro t
    by_cases h : g t x ∈ core g D
    · exact ⟨0, fun _ => h⟩
    · obtain ⟨n, hn⟩ : ∃ n, g t x ∉ pruned g D n := by
        by_contra h'
        push Not at h'
        exact h (mem_iInter.2 h')
      exact ⟨n, fun h' => absurd h' hn⟩
  choose n hn using h1
  have h2 : x ∈ pruned g D (Finset.univ.sup n + 1) := mem_iInter.1 hx _
  refine h2.2.trans (ncard_le_ncard ?_ (toFinite _))
  rintro t ⟨ht, ht'⟩
  exact ⟨ht, hn t (antitone_pruned (Finset.le_sup (Finset.mem_univ t)) ht')⟩

section Measure

variable [Fintype L] [MeasurableSpace X] {μ : Measure X}

theorem measurableSet_links (hD : ∀ t, MeasurableSet (D t)) (hg : ∀ t, Measurable (g t)) {A : Set X}
    (hA : MeasurableSet A) (t : L) : MeasurableSet {x | t ∈ links g D A x} := (hD t).inter (hg t hA)

theorem measurableSet_prune (hD : ∀ t, MeasurableSet (D t)) (hg : ∀ t, Measurable (g t)) {A : Set X}
    (hA : MeasurableSet A) : MeasurableSet (prune g D A) := by
  have h1 : prune g D A = A ∩ ⋃ (t : L) (u : L) (_ : t ≠ u), {x | t ∈ links g D A x} ∩ {x | u ∈ links g D A x} := by
    ext x
    simp only [prune, mem_setOf_eq, mem_inter_iff, mem_iUnion, exists_prop]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      obtain ⟨t, ht, u, hu, htu⟩ := (one_lt_ncard (toFinite _)).1 h
      exact ⟨t, u, htu, ht, hu⟩
    · rintro ⟨t, u, htu, ht, hu⟩
      exact (one_lt_ncard (toFinite _)).2 ⟨t, ht, u, hu, htu⟩
  rw [h1]
  exact hA.inter (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ =>
    (measurableSet_links hD hg hA t).inter (measurableSet_links hD hg hA u))

theorem measurableSet_pruned (hD : ∀ t, MeasurableSet (D t)) (hg : ∀ t, Measurable (g t)) (n : ℕ) :
    MeasurableSet (pruned g D n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact measurableSet_prune hD hg ih

/-- The sum of the degrees inside `A`. -/
noncomputable def degreeSum (μ : Measure X) (g : L → X → X) (D : L → Set X) (A : Set X) : ℝ≥0∞ :=
  ∑ t, μ (A ∩ {x | t ∈ links g D A x})

/-- **One step of the removal** costs at most twice the volume of the removed points, because each of them has at
most one edge. -/
theorem degreeSum_le_prune (hG : IsGraph g bar D) (hD : ∀ t, MeasurableSet (D t))
    (hg : ∀ t, MeasurePreserving (g t) μ μ) {A : Set X} (hA : MeasurableSet A) :
    degreeSum μ g D A ≤ degreeSum μ g D (prune g D A) + 2 * μ (A \ prune g D A) := by
  classical
  have hm := fun t => (hg t).measurable
  set A' := prune g D A with hA'
  have hA'm : MeasurableSet A' := measurableSet_prune hD hm hA
  -- the edges that leave a removed point
  let S : L → Set X := fun t => (A \ A') ∩ {x | t ∈ links g D A x}
  have hS : ∀ t, MeasurableSet (S t) := fun t => (hA.diff hA'm).inter (measurableSet_links hD hm hA t)
  have h1 : ∑ t, μ (S t) ≤ μ (A \ A') := by
    have h2 := sum_measure_le_mul (μ := μ) hS (hA.diff hA'm) (fun t => inter_subset_left) 1 fun x hx => by
      have h3 : {t | x ∈ S t} = links g D A x := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [h3]
      by_contra h4
      exact hx.2 ⟨hx.1, by omega⟩
    rwa [Nat.cast_one, one_mul] at h2
  -- an edge of `A` joins two points that remain, or it leaves a removed point, or its opposite does
  have h2 : ∀ t, μ (A ∩ {x | t ∈ links g D A x}) ≤ μ (A' ∩ {x | t ∈ links g D A' x}) + μ (S t) + μ (S (bar t)) := by
    intro t
    have h3 : μ (g t ⁻¹' S (bar t)) = μ (S (bar t)) := (hg t).measure_preimage (hS _).nullMeasurableSet
    rw [← h3]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    rintro x ⟨hx, hx1, hx2⟩
    by_cases h4 : x ∈ A'
    · by_cases h5 : g t x ∈ A'
      · exact Or.inl (Or.inl ⟨h4, hx1, h5⟩)
      · refine Or.inr ⟨⟨hx2, h5⟩, hG.mem t x hx1, ?_⟩
        rw [hG.back]
        exact hx
    · exact Or.inl (Or.inr ⟨⟨hx, h4⟩, hx1, hx2⟩)
  have h3 : ∑ t, μ (S (bar t)) = ∑ t, μ (S t) :=
    (Equiv.sum_comp (⟨bar, bar, hG.bar_bar, hG.bar_bar⟩ : L ≃ L) fun t => μ (S t))
  calc degreeSum μ g D A ≤ ∑ t, (μ (A' ∩ {x | t ∈ links g D A' x}) + μ (S t) + μ (S (bar t))) :=
        Finset.sum_le_sum fun t _ => h2 t
    _ = degreeSum μ g D A' + (∑ t, μ (S t) + ∑ t, μ (S t)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3, add_assoc]
        rfl
    _ ≤ degreeSum μ g D A' + 2 * μ (A \ A') := by
        rw [two_mul]
        exact add_le_add le_rfl (add_le_add h1 h1)

theorem degreeSum_pruned (hG : IsGraph g bar D) (hD : ∀ t, MeasurableSet (D t))
    (hg : ∀ t, MeasurePreserving (g t) μ μ) [IsFiniteMeasure μ] (n : ℕ) :
    (degreeSum μ g D univ).toReal - 2 * (μ univ).toReal ≤
      (degreeSum μ g D (pruned g D n)).toReal - 2 * (μ (pruned g D n)).toReal := by
  have hfin : ∀ A, degreeSum μ g D A ≠ ⊤ := fun A => ENNReal.sum_ne_top.2 fun t _ => measure_ne_top _ _
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine ih.trans ?_
    have hA := measurableSet_pruned hD (fun t => (hg t).measurable) n
    have hA' := measurableSet_pruned hD (fun t => (hg t).measurable) (n + 1)
    have h1 := degreeSum_le_prune hG hD hg hA
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hfin _, ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)⟩) h1
    rw [ENNReal.toReal_add (hfin _) (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)), ENNReal.toReal_mul,
      measure_diff (prune_subset _) hA'.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (prune_subset _)) (measure_ne_top _ _), ENNReal.toReal_ofNat] at h2
    change _ ≤ (degreeSum μ g D (prune g D (pruned g D n))).toReal - 2 * (μ (prune g D (pruned g D n))).toReal
    linarith

/-- **The core has a branching point** if the sum of all degrees is greater than twice the volume. -/
theorem exists_core (hG : IsGraph g bar D) (hD : ∀ t, MeasurableSet (D t))
    (hg : ∀ t, MeasurePreserving (g t) μ μ) [IsFiniteMeasure μ] (h : 2 * μ univ < ∑ t, μ (D t)) :
    ∃ x ∈ core g D, 3 ≤ (links g D (core g D) x).ncard := by
  have hfin : ∀ A, degreeSum μ g D A ≠ ⊤ := fun A => ENNReal.sum_ne_top.2 fun t _ => measure_ne_top _ _
  have hm := fun t => (hg t).measurable
  have hA := measurableSet_pruned (g := g) hD hm
  have hcore : MeasurableSet (core g D) := MeasurableSet.iInter hA
  by_contra! hc
  -- then the sum of the degrees in the core is at most twice its volume
  have h1 : degreeSum μ g D (core g D) ≤ 2 * μ (core g D) := by
    have h2 := sum_measure_le_mul (μ := μ) (s := fun t => core g D ∩ {x | t ∈ links g D (core g D) x})
      (fun t => hcore.inter (measurableSet_links hD hm hcore t)) hcore (fun t => inter_subset_left) 2 fun x hx => by
        have h3 : {t | x ∈ core g D ∩ {x | t ∈ links g D (core g D) x}} = links g D (core g D) x := by
          ext t
          exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
        rw [h3]
        exact Nat.lt_succ_iff.1 (hc x hx)
    exact_mod_cast h2
  -- the removal and the passage to the limit
  have h2 : Tendsto (fun n => (degreeSum μ g D (pruned g D n)).toReal) atTop
      (𝓝 (degreeSum μ g D (core g D)).toReal) := by
    refine (ENNReal.tendsto_toReal (hfin _)).comp (tendsto_finsetSum _ fun t _ => ?_)
    have h3 : core g D ∩ {x | t ∈ links g D (core g D) x} =
        ⋂ n, pruned g D n ∩ {x | t ∈ links g D (pruned g D n) x} := by
      ext x
      simp only [core, links, mem_inter_iff, mem_iInter, mem_setOf_eq]
      exact ⟨fun h n => ⟨h.1 n, h.2.1, h.2.2 n⟩, fun h => ⟨fun n => (h n).1, (h 0).2.1, fun n => (h n).2.2⟩⟩
    rw [h3]
    refine tendsto_measure_iInter_atTop (fun n => ((hA n).inter (measurableSet_links hD hm (hA n) t)).nullMeasurableSet)
      (fun n k hnk x hx => ⟨antitone_pruned hnk hx.1, hx.2.1, antitone_pruned hnk hx.2.2⟩) ⟨0, measure_ne_top _ _⟩
  have h3 : Tendsto (fun n => (μ (pruned g D n)).toReal) atTop (𝓝 (μ (core g D)).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun n => (hA n).nullMeasurableSet) antitone_pruned ⟨0, measure_ne_top _ _⟩)
  have h4 := ge_of_tendsto (h2.sub (h3.const_mul 2)) (Eventually.of_forall (degreeSum_pruned hG hD hg))
  have h5 : degreeSum μ g D univ = ∑ t, μ (D t) := by
    refine Finset.sum_congr rfl fun t _ => congrArg μ ?_
    ext x
    exact ⟨fun h => h.2.1, fun h => ⟨mem_univ _, h, mem_univ _⟩⟩
  rw [← h5] at h
  have h6 := ENNReal.toReal_strict_mono (hfin _) h
  have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h6 h7
  linarith

end Measure

end Paper4
