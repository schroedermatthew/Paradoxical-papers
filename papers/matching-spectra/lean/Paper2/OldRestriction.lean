import Paper2.Spectra

/-!
# Restricting a Borel load to the old tree (§8.2)

A source of the old tree sees every edge at its image in the completed
graph. At a target we only keep the old edges, so its incoming total can
decrease. The label of an old edge can depend on the vertex, provided the
two endpoints agree and the color tests are measurable.
-/

noncomputable section
open Classical

namespace Paper2.Graph

variable {U V I J : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {G : Graph U I} {H : Graph V J}

/-- The local data of the old tree in a larger graph. Only the injectivity
on active stars is needed, so the vertex map itself may be many-to-one. -/
structure OldCopy (G : Graph U I) (H : Graph V J) where
  vertex : U → V
  color : U → I → J
  same : ∀ x i, x ∈ G.active i → color (G.turn i x) i = color x i
  active : ∀ x i, x ∈ G.active i → vertex x ∈ H.active (color x i)
  turns : ∀ x i, x ∈ G.active i → vertex (G.turn i x) = H.turn (color x i) (vertex x)
  proper : ∀ x i j, x ∈ G.active i → x ∈ G.active j → color x i = color x j → i = j

namespace OldCopy

variable (E : OldCopy G H)

/-- All incident names at a completed source are accounted for. No such
condition is imposed at terminals on the target side. -/
def FullAt (x : U) : Prop :=
  ∀ j, E.vertex x ∈ H.active j → ∃ i, x ∈ G.active i ∧ E.color x i = j

def restrict (w : V → J → ℕ) (x : U) (i : I) :=
  if x ∈ G.active i then w (E.vertex x) (E.color x i) else 0

variable {w : V → J → ℕ}

theorem valid (hw : H.Valid w) : G.Valid (E.restrict w) := by
  refine ⟨fun _ _ h => ite_eq_right h, ?_⟩
  intro x i hx
  simp only [restrict, ite_eq_left hx, ite_eq_left (G.stays _ _ hx), E.same _ _ hx,
    E.turns _ _ hx, hw.symm _ _ (E.active _ _ hx)]

section Counts

variable [Fintype I] [Fintype J]

private def kept (x : U) : Finset J :=
  (Finset.univ.filter fun i => x ∈ G.active i).image (E.color x)

omit [Fintype J] in
private theorem kept_sum (w : V → J → ℕ) (x : U) :
    ∑ i, E.restrict w x i = ∑ j ∈ E.kept x, w (E.vertex x) j := by
  unfold restrict kept
  rw [Finset.sum_image, Finset.sum_filter]
  intro i hi j hj
  exact E.proper _ _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem total_le (w : V → J → ℕ) (x : U) :
    ∑ i, E.restrict w x i ≤ ∑ j, w (E.vertex x) j := by
  rw [E.kept_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem total_eq (hw : H.Valid w) (x : U) (hx : E.FullAt x) :
    ∑ i, E.restrict w x i = ∑ j, w (E.vertex x) j := by
  rw [E.kept_sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hn
  apply hw.off
  intro h
  obtain ⟨i, hi, he⟩ := hx j h
  exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, he⟩)

theorem capacity {A : Set U} {B : Set V} {k : ℕ}
    (sides : ∀ x, E.vertex x ∈ B ↔ x ∈ A) (full : ∀ x ∈ A, E.FullAt x)
    (hw : H.Capacity B w k) : G.Capacity A (E.restrict w) k := by
  refine ⟨E.valid hw.toValid, ?_, ?_⟩
  · intro x hx
    rw [E.total_eq hw.toValid x (full x hx)]
    exact hw.source _ ((sides x).mpr hx)
  · intro x hx
    exact (E.total_le w x).trans (hw.target _ (mt (sides x).mp hx))

end Counts

section Borel

variable [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [Finite J]

theorem measurable (hv : Measurable E.vertex)
    (ht : ∀ i j, MeasurableSet {x | x ∈ G.active i ∧ E.color x i = j})
    (hw : Measurable w) : Measurable (E.restrict w) := by
  apply Measurable.of_eval
  intro i S hs
  have he : (fun x => E.restrict w x i) ⁻¹' S =
      (⋃ j, {x | x ∈ G.active i ∧ E.color x i = j} ∩
        ((fun x => w (E.vertex x) j) ⁻¹' S)) ∪
      (G.active i)ᶜ ∩ ((fun _ : U => (0 : ℕ)) ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hx : x ∈ G.active i
    · simp [restrict, hx]
    · simp [restrict, hx]
  rw [he]
  exact (MeasurableSet.iUnion fun j =>
      (ht i j).inter (((measurable_pi_apply j).comp (hw.comp hv)) hs)).union
    ((G.clopen i).compl.2.measurableSet.inter (measurable_const hs))

end Borel

variable [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [Fintype I] [Fintype J]

include E in
theorem coverage {A : Set U} {B : Set V}
    (hv : Measurable E.vertex)
    (ht : ∀ i j, MeasurableSet {x | x ∈ G.active i ∧ E.color x i = j})
    (sides : ∀ x, E.vertex x ∈ B ↔ x ∈ A) (full : ∀ x ∈ A, E.FullAt x) :
    H.borelCoverage B ⊆ G.borelCoverage A := by
  rintro k ⟨w, hw, hm⟩
  exact ⟨E.restrict w, E.capacity sides full hw, E.measurable hv ht hm⟩

end OldCopy

/-- In the original palette the old colors usually occupy a fixed subset
of the names. In this case there are no extra measurability tests. -/
theorem restrict_borel_coverage [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V]
    [Fintype I] [Fintype J] {A : Set U} {B : Set V}
    (f : U → V) (hf : Measurable f) (e : I ↪ J)
    (ha : ∀ x i, x ∈ G.active i → f x ∈ H.active (e i))
    (he : ∀ x i, x ∈ G.active i → f (G.turn i x) = H.turn (e i) (f x))
    (hs : ∀ x, f x ∈ B ↔ x ∈ A)
    (hc : ∀ x ∈ A, ∀ j, f x ∈ H.active j → ∃ i, x ∈ G.active i ∧ e i = j) :
    H.borelCoverage B ⊆ G.borelCoverage A := by
  let E : OldCopy G H := ⟨f, fun _ => e, fun _ _ _ => rfl, ha, he,
    fun _ _ _ _ _ h => e.injective h⟩
  apply E.coverage hf _ hs hc
  intro i j
  change MeasurableSet {x | x ∈ G.active i ∧ e i = j}
  by_cases h : e i = j
  · simpa [h] using (G.clopen i).2.measurableSet
  · simp [h]

end Paper2.Graph

