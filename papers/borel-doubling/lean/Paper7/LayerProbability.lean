import Paper7.LayerProbabilityAverage
import Paper7.LayerProbabilityCounts
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Paper 7, §14.4. An invariant probability on the common label space

The ambient space need only be metrizable. Compactness is required of
the nested layers themselves. A generator need preserve only the layers
strictly after its own index. Its period recovers inverse invariance.
-/

noncomputable section
open MeasureTheory Set Function
namespace Paper7.LayerProbability

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Membership is unchanged, in both directions, by each generator. -/
def Stable (f : ℕ → X ≃ₜ X) (Y : Set X) : Prop := ∀ j x, x ∈ Y ↔ f j x ∈ Y

variable {f : ℕ → X ≃ₜ X} {Y : Set X}

/-- Restriction of a generator to the invariant labels. -/
def induced (st : Stable f Y) (j : ℕ) : Y ≃ₜ Y := (f j).subtype (st j)

@[simp] theorem induced_val (st : Stable f Y) (j : ℕ) (x : Y) :
    (induced st j x : X) = f j x := rfl

theorem induced_iterate (st : Stable f Y) (j k : ℕ) (x : Y) :
    ((induced st j : Y → Y)^[k] x : X) = (f j : X → X)^[k] x :=
  (show Semiconj (Subtype.val : Y → X) (induced st j) (f j) from fun _ => rfl).iterate_right k x

theorem induced_order (st : Stable f Y) (order : ∀ j, (f j : X → X)^[n] = id) (j : ℕ) :
    (induced st j : Y → Y)^[n] = id := by
  funext x
  apply Subtype.ext
  rw [induced_iterate,order]
  rfl

theorem induced_commute (st : Stable f Y)
    (comm : ∀ i j, Function.Commute (f i) (f j)) (i j : ℕ) :
    Function.Commute (induced st i) (induced st j) :=
  fun x => Subtype.ext (comm i j x.val)

theorem stable_intersection (f : ℕ → X ≃ₜ X) (K : ℕ → Set X)
    (nested : ∀ k, K (k+1) ⊆ K k)
    (later : ∀ j k, j < k → f j '' K k ⊆ K k)
    (hn : 0 < n) (order : ∀ j, (f j : X → X)^[n] = id) :
    Stable f (⋂ k, K k) := by
  have mono : Antitone K := antitone_nat_of_succ_le nested
  have into (j) : MapsTo (f j) (⋂ k, K k) (⋂ k, K k) := by
    intro x hx
    refine mem_iInter.mpr fun k => ?_
    let m := max k (j+1)
    exact mono (le_max_left k (j+1))
      (later j m (le_max_right k (j+1)) ⟨x,mem_iInter.mp hx m,rfl⟩)
  intro j x
  refine ⟨fun hx => into j hx,fun hx => ?_⟩
  have a := (into j).iterate (n-1) hx
  rw [← iterate_succ_apply,show (n-1).succ = n by omega,order] at a
  exact a

variable [TopologicalSpace.MetrizableSpace X]

theorem compact_intersection (K : ℕ → Set X) (nested : ∀ k, K (k+1) ⊆ K k)
    (ne : ∀ k, (K k).Nonempty) (ck : ∀ k, IsCompact (K k)) :
    (⋂ k, K k).Nonempty ∧ IsCompact (⋂ k, K k) := by
  have closed (k : ℕ) := (ck k).isClosed
  exact ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K nested ne (ck 0) closed,
    (ck 0).of_isClosed_subset (isClosed_iInter closed) (iInter_subset K 0)⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Invariant Borel probability on any nonempty compact stable subset. -/
theorem on_compact (st : Stable f Y) (ne : Y.Nonempty) (ck : IsCompact Y)
    (hn : 0 < n) (order : ∀ j, (f j : X → X)^[n] = id)
    (comm : ∀ i j, Function.Commute (f i) (f j)) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ ∀ j, MeasurePreserving (induced st j) μ μ := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp ck
  obtain ⟨x,hx⟩ := ne
  exact simultaneous (⟨x,hx⟩ : Y) (fun j => induced st j) (fun j => (induced st j).continuous)
    hn (induced_order st order) (induced_commute st comm)

/-- One probability works for all layers. In particular every label
translation by a finite power of any of the generators preserves it. -/
theorem layers (f : ℕ → X ≃ₜ X) (K : ℕ → Set X)
    (nested : ∀ k, K (k+1) ⊆ K k)
    (ne : ∀ k, (K k).Nonempty) (ck : ∀ k, IsCompact (K k))
    (later : ∀ j k, j < k → f j '' K k ⊆ K k)
    (hn : 0 < n) (order : ∀ j, (f j : X → X)^[n] = id)
    (comm : ∀ i j, Function.Commute (f i) (f j)) :
    let Z := ⋂ k, K k
    Z.Nonempty ∧ IsCompact Z ∧ ∃ st : Stable f Z, ∃ μ : Measure Z,
      IsProbabilityMeasure μ ∧ ∀ j, MeasurePreserving (induced st j) μ μ := by
  obtain ⟨a,b⟩ := compact_intersection K nested ne ck
  have st := stable_intersection f K nested later hn order
  exact ⟨a,b,st,on_compact st a b hn order comm⟩

omit [TopologicalSpace.MetrizableSpace X] in
/-- Invariance extends to the whole subgroup of homeomorphisms generated
by the restricted cyclic translations. -/
theorem generated {μ : Measure X} (iso : ℕ → X ≃ₜ X)
    (inv : ∀ j, MeasurePreserving (iso j) μ μ)
    {g : X ≃ₜ X} (hg : g ∈ Subgroup.closure (range iso)) :
    MeasurePreserving g μ μ := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j,rfl⟩ := hg
    exact inv j
  | one => exact MeasurePreserving.id μ
  | mul g h _ _ a b => exact a.comp b
  | inv g _ a => exact MeasurePreserving.symm g.toMeasurableEquiv a

end Paper7.LayerProbability
