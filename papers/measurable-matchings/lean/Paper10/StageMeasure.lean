import Paper10.Stage
import Mathlib.MeasureTheory.Measure.Real

/-!
# Paper 10: the measures of tails, heads and clusters (Section 5)

Formulas (9), (13) and (14), and the estimate for the measure of the set `𝒩_k`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {G : SimpleGraph X} {m : X → X} {n l k k' : ℕ} {φ : X → ℝ} {x x' v w : X}

namespace Stage

variable {R : MPRel μ} (St : Stage R G m n l φ)
include St

/-- The points of a cluster belong to one component. -/
theorem rel_clus (h : v ∈ clus G m n l φ k x) : R.r x v := by
  have hx := St.mem_root h
  rcases cluster_subset St.matching St.dbl_closed St.disjoint_roots hx h with ⟨a, -, -, u, hu, h1⟩ | ⟨a, -, -, u, hu, h1⟩
  · have h2 := St.free_clus (k := k) hx
    rw [clus] at h2
    rw [h2, mem_singleton_iff] at hu
    exact hu ▸ h1.rel St.graph
  · have h2 := St.free_clus (k := k) hx
    rw [clus] at h2
    rw [h2, mem_singleton_iff] at hu
    exact hu ▸ h1.rel St.graph

variable [MeasurableEq X]

theorem measurableSet_dbl : MeasurableSet (Dbl G m univ k) :=
  (measurableSet_ev St.graph St.measurable MeasurableSet.univ).inter (measurableSet_od St.graph St.measurable MeasurableSet.univ)

theorem measurableSet_tail : MeasurableSet (Tail G m univ k) :=
  (measurableSet_ev St.graph St.measurable MeasurableSet.univ).diff (measurableSet_od St.graph St.measurable MeasurableSet.univ)

theorem measurableSet_head : MeasurableSet (Head G m univ k) :=
  (measurableSet_od St.graph St.measurable MeasurableSet.univ).diff (measurableSet_ev St.graph St.measurable MeasurableSet.univ)

theorem measurableSet_reached : MeasurableSet (reached G m k) :=
  (measurableSet_ev St.graph St.measurable MeasurableSet.univ).union (measurableSet_od St.graph St.measurable MeasurableSet.univ)

theorem measurableSet_roots : MeasurableSet (roots G m n l) :=
  St.measurableSet_tail.diff (measurableSet_od St.graph St.measurable MeasurableSet.univ)

/-- The clusters are Borel sets of pairs. -/
theorem measurable_clus (k : ℕ) : Measurable fun q : X × X => q.2 ∈ clus G m n l φ k q.1 := by
  have hS := St.measurableSet_roots
  have hB := St.measurableSet_dbl (k := n)
  induction k with
  | zero => exact (hS.mem.comp measurable_fst).and (measurable_snd.eq measurable_fst)
  | succ k ih =>
    -- being eligible is a Borel condition
    have hEl : Measurable fun q : X × X => Eligible G m (Dbl G m univ n) (clus G m n l φ k) k q.1 q.2 := by
      have h1 : (fun q : X × X => Eligible G m (Dbl G m univ n) (clus G m n l φ k) k q.1 q.2) = fun q => q.2 ∈ Dbl G m univ n ∧
          (∀ x', R.r q.2 x' → q.2 ∉ clus G m n l φ k x') ∧
          ∃ w, R.r q.1 w ∧ (w ∈ Ev G m (clus G m n l φ k q.1) k ∧ (G.Adj w q.2 ∨ G.Adj w (m q.2))) := by
        funext q
        refine propext (and_congr_right fun _ => and_congr ?_ ?_)
        · exact ⟨fun h x' _ => h x', fun h x' h' => h x' (R.equiv.symm (St.rel_clus h')) h'⟩
        · exact ⟨fun ⟨w, h, h'⟩ => ⟨w, St.rel_clus (ev_subset h), h, h'⟩, fun ⟨w, _, h, h'⟩ => ⟨w, h, h'⟩⟩
      rw [h1]
      refine (hB.mem.comp measurable_snd).and (Measurable.and ?_ ?_)
      · exact R.measurable_forall (Q := fun (q : X × X) x' => q.2 ∉ clus G m n l φ k x') measurable_snd
          (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).not
      · refine R.measurable_exists (Q := fun (q : X × X) w => w ∈ Ev G m (clus G m n l φ k q.1) k ∧
          (G.Adj w q.2 ∨ G.Adj w (m q.2))) measurable_fst ?_
        refine Measurable.and ((measurable_ev St.graph St.measurable ih).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) (Measurable.or ?_ ?_)
        · exact St.graph.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
        · exact St.graph.measurable.comp (measurable_snd.prodMk (St.measurable.comp (measurable_snd.comp measurable_fst)))
    have h1 : (fun q : X × X => q.2 ∈ clus G m n l φ (k + 1) q.1) = fun q => q.2 ∈ clus G m n l φ k q.1 ∨
        (Eligible G m (Dbl G m univ n) (clus G m n l φ k) k q.1 q.2 ∧ ∀ x', R.r q.2 x' →
          (Eligible G m (Dbl G m univ n) (clus G m n l φ k) k x' q.2 → φ q.1 ≤ φ x')) := by
      funext q
      refine propext (or_congr_right (and_congr_right fun _ => ⟨fun h x' _ => h x', fun h x' h' => h x' ?_ h'⟩))
      obtain ⟨-, -, w, hw, h2⟩ := h'
      have h3 := St.rel_clus (ev_subset hw)
      rcases h2 with h2 | h2
      · exact R.equiv.symm (R.equiv.trans h3 (St.graph.rel h2))
      · refine R.equiv.symm (R.equiv.trans h3 (R.equiv.trans (St.graph.rel h2) ?_))
        by_cases h4 : m q.2 = q.2
        · rw [h4]; exact R.refl _
        · exact R.equiv.symm (St.graph.rel (St.matching.adj _ h4))
    rw [h1]
    refine ih.or (hEl.and ?_)
    refine R.measurable_forall (Q := fun (q : X × X) x' => Eligible G m (Dbl G m univ n) (clus G m n l φ k) k x' q.2 →
      φ q.1 ≤ φ x') measurable_snd (Measurable.imp ?_ ?_)
    · exact hEl.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    · exact measurableSet_setOfPred.1 (measurableSet_le (St.measurable_order.comp (measurable_fst.comp measurable_fst))
        (St.measurable_order.comp measurable_snd))

theorem measurableSet_allC : MeasurableSet (allC G m n l φ k) :=
  R.measurableSet_exists (St.measurable_clus k) fun _ _ h => St.rel_clus h

theorem measurableSet_allT : MeasurableSet (allT G m n l φ k) :=
  R.measurableSet_exists (measurable_tail St.graph St.measurable (St.measurable_clus l)) fun _ _ h => St.rel_clus (ev_subset h.1)

theorem measurableSet_allH : MeasurableSet (allH G m n l φ k) :=
  R.measurableSet_exists (measurable_head St.graph St.measurable (St.measurable_clus l)) fun _ _ h => St.rel_clus (od_subset h.1)

theorem measurableSet_allB : MeasurableSet (allB G m n l φ k) :=
  R.measurableSet_exists (measurable_dbl St.graph St.measurable (St.measurable_clus l)) fun _ _ h => St.rel_clus (ev_subset h.1)

theorem measurableSet_newSet : MeasurableSet (newSet G m n l φ k) :=
  ((St.measurableSet_reached.diff St.measurableSet_reached).union (St.measurableSet_tail.diff St.measurableSet_roots)).union
    (St.measurableSet_allC.diff St.measurableSet_allC)

theorem measurable_partner_rel (x : X) : R.r x (m x) := by
  by_cases h : m x = x
  · rw [h]; exact R.refl x
  · exact St.graph.rel (St.matching.adj x h)

/-- Formula (9): `μ(T_n) = μ(H_n) + u`. -/
theorem measure_tail (hk : k ≤ n + (2 * l + 1)) :
    μ (Tail G m univ k) = μ (Head G m univ k) + μ {x | m x = x} := by
  have hU : MeasurableSet {x | m x = x} := (St.measurable.eq measurable_id).setOf
  have h1 := image_head (St.free_le hk) St.matching
  rw [free_univ] at h1
  have h2 : {x | m x = x} ⊆ Tail G m univ k := fun x hx => by
    have h3 : x ∈ Free m univ := by rw [free_univ]; exact hx
    exact ⟨free_subset_ev h3, fun h => Set.disjoint_left.1 (St.free_le hk) h3 h⟩
  rw [R.measure_image St.measurable St.measurable_partner_rel St.measurableSet_head (St.measurableSet_tail.diff hU)
    St.matching.injective.injOn h1, measure_sdiff_add_inter _ hU |>.symm.trans ?_]
  · rw [inter_eq_right.2 h2]

/-- Formula (13): `μ(𝒯_k) = μ(ℋ_k) + μ(S)`. -/
theorem measure_allT : μ (allT G m n l φ k) = μ (allH G m n l φ k) + μ (roots G m n l) := by
  have hroot : ∀ {x}, x ∈ roots G m n l → Free m (clus G m n l φ l x) = {x} := fun hx => St.free_clus hx
  have h1 : m '' allH G m n l φ k = allT G m n l φ k \ roots G m n l := by
    have h2 : ∀ {x}, x ∈ roots G m n l → m '' Head G m (clus G m n l φ l x) k = Tail G m (clus G m n l φ l x) k \ {x} := fun hx => by
      rw [image_head (disjoint_free_od (hroot hx)) St.matching, hroot hx]
    ext v
    constructor
    · rintro ⟨w, ⟨x, hw⟩, rfl⟩
      have hx := St.mem_root (od_subset hw.1)
      have h3 : m w ∈ Tail G m (clus G m n l φ l x) k \ {x} := h2 hx ▸ mem_image_of_mem m hw
      refine ⟨⟨x, h3.1⟩, fun h4 => h3.2 ?_⟩
      by_contra h5
      exact Set.disjoint_left.1 St.disjoint_roots h4 (St.clus_partner (ev_subset h3.1.1) h5).1
    · rintro ⟨⟨x, hv⟩, h3⟩
      have hx := St.mem_root (ev_subset hv.1)
      have h4 : v ∈ m '' Head G m (clus G m n l φ l x) k := by
        rw [h2 hx]; exact ⟨hv, fun h5 => h3 (by rw [mem_singleton_iff.1 h5]; exact hx)⟩
      obtain ⟨w, hw, rfl⟩ := h4
      exact ⟨w, ⟨x, hw⟩, rfl⟩
  have h2 : roots G m n l ⊆ allT G m n l φ k := fun x hx => by
    have h3 : x ∈ Free m (clus G m n l φ l x) := by rw [hroot hx]; rfl
    exact ⟨x, free_subset_ev h3, fun h => Set.disjoint_left.1 (disjoint_free_od (hroot hx)) h3 h⟩
  rw [R.measure_image St.measurable St.measurable_partner_rel St.measurableSet_allH (St.measurableSet_allT.diff St.measurableSet_roots)
    St.matching.injective.injOn h1, measure_sdiff_add_inter _ St.measurableSet_roots |>.symm.trans ?_]
  · rw [inter_eq_right.2 h2]

/-- The tails that do not belong to `S` become double in the next `2l + 1` steps. -/
theorem tail_diff_subset : Tail G m univ n \ roots G m n l ⊆ Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n := by
  rintro x ⟨h1, h2⟩
  exact ⟨⟨ev_mono (by omega) h1.1, by_contra fun h => h2 ⟨h1, h⟩⟩, fun h => h1.2 h.2⟩

variable [IsFiniteMeasure μ]

/-- Formula (14): `μ(H_n) ≤ μ(T_n) ≤ μ(S) + β`. -/
theorem tail_le : μ.real (Head G m univ n) ≤ μ.real (Tail G m univ n) ∧
    μ.real (Tail G m univ n) ≤ μ.real (roots G m n l) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n) := by
  constructor
  · rw [measureReal_def, measureReal_def, St.measure_tail (by omega)]
    exact ENNReal.toReal_mono (by finiteness) le_self_add
  · calc μ.real (Tail G m univ n) ≤ μ.real (roots G m n l ∪ (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n)) := by
          refine measureReal_mono fun x hx => ?_
          by_cases h : x ∈ roots G m n l
          · exact .inl h
          · exact .inr (St.tail_diff_subset ⟨hx, h⟩)
      _ ≤ _ := measureReal_union_le _ _

theorem unmatched_le : μ.real {x | m x = x} ≤ μ.real (Tail G m univ n) :=
  measureReal_mono (St.unmatched_subset.trans fun _ h => h.1)

/-- The numbers `A_k = μ(𝒯_k)`, `μ(ℋ_k)` and `μ(S)`. -/
theorem allT_eq : μ.real (allT G m n l φ k) = μ.real (allH G m n l φ k) + μ.real (roots G m n l) := by
  rw [measureReal_def, St.measure_allT, ENNReal.toReal_add (by finiteness) (by finiteness)]; rfl

/-- The measure of `𝒩_k` is at most `ξ + β + μ(𝒞_{k+1}) - μ(𝒞_k)`. -/
theorem newSet_le : μ.real (newSet G m n l φ k) ≤ μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) +
    μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n) + (μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k)) := by
  have h1 : allC G m n l φ k ⊆ allC G m n l φ (k + 1) := fun v ⟨x, h⟩ => ⟨x, St.clus_mono (Nat.le_succ k) h⟩
  have h2 : reached G m (n + 1) ⊆ reached G m (n + (2 * l + 1)) := union_subset_union (ev_mono (by omega)) (od_mono (by omega))
  refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact measureReal_mono (sdiff_subset_sdiff_left h2)
  · exact measureReal_mono St.tail_diff_subset
  · rw [measureReal_sdiff h1 St.measurableSet_allC]

end Stage

end Paper10
