import Paper10.Borel
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Paper 10: countably many Borel sets of pairwise disjoint paths (Section 2)

The paths of length `l` in a locally finite Borel graph are covered by countably many Borel sets `Turn G φ l w`, each of which consists
of pairwise disjoint paths. The sets `Box φ l w` form a countable family of Borel sets of paths that separates any path from finitely many
others. A path belongs to `Turn G φ l w` if it belongs to `Box φ l w` and no other path of length `l` that meets it does.
-/

namespace Paper10

open MeasureTheory Set Function

variable {X : Type*}

/-- `p 0, …, p l` is a path of `G`. -/
structure GPath (G : SimpleGraph X) (p : ℕ → X) (l : ℕ) : Prop where
  inj : ∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j
  adj : ∀ i < l, G.Adj (p i) (p (i + 1))

/-- The paths of length `l` that satisfy finitely many conditions `φ (p i) < q` or `¬ φ (p i) < q` with rational numbers `q`. -/
def Box (φ : X → ℝ) (l : ℕ) (w : List (ℕ × ℚ × Bool)) : Set (ℕ → X) :=
  {p | ∀ t ∈ w, t.1 ≤ l → (φ (p t.1) < t.2.1 ↔ t.2.2 = true)}

/-- The paths of length `l` in `Box φ l w` that meet no other path of this kind. -/
def Turn (G : SimpleGraph X) (φ : X → ℝ) (l : ℕ) (w : List (ℕ × ℚ × Bool)) : Set (ℕ → X) :=
  {p | GPath G p l ∧ p ∈ Box φ l w ∧ ∀ p', GPath G p' l → (∃ i ≤ l, ∃ j ≤ l, p i = p' j) → p' ∈ Box φ l w → ∀ i ≤ l, p i = p' i}

variable {G : SimpleGraph X} {φ : X → ℝ} {l : ℕ} {w : List (ℕ × ℚ × Bool)} {p p' : ℕ → X}

/-- Two paths of `Turn G φ l w` with a common point are equal. -/
theorem Turn.eq (h : p ∈ Turn G φ l w) (h' : p' ∈ Turn G φ l w) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) (e : p i = p' j) :
    ∀ k ≤ l, p k = p' k := h.2.2 p' h'.1 ⟨i, hi, j, hj, e⟩ h'.2.1

theorem GPath.congr (h : GPath G p l) (hpp : ∀ i ≤ l, p i = p' i) : GPath G p' l :=
  ⟨fun i hi j hj e => h.inj i hi j hj (by rw [hpp i hi, hpp j hj, e]),
    fun i hi => by rw [← hpp i hi.le, ← hpp (i + 1) hi]; exact h.adj i hi⟩

/-- The set of the ends of all walks of length `n` from the points of a finite set is finite. -/
theorem finite_walks (hfin : ∀ x, (G.neighborSet x).Finite) {B : Set X} (hB : B.Finite) (n : ℕ) :
    ∃ C : Set X, C.Finite ∧ ∀ (p : ℕ → X) (a c : ℕ), c ≤ n → p a ∈ B → (∀ i < c, G.Adj (p (a + i)) (p (a + i + 1))) → p (a + c) ∈ C := by
  induction n with
  | zero => exact ⟨B, hB, fun p a c hc h _ => by rw [Nat.le_zero.1 hc]; exact h⟩
  | succ n ih =>
    obtain ⟨C, hC, h1⟩ := ih
    refine ⟨C ∪ ⋃ x ∈ C, G.neighborSet x, hC.union (hC.biUnion fun x _ => hfin x), fun p a c hc h2 h3 => ?_⟩
    rcases hc.lt_or_eq with h4 | rfl
    · exact .inl (h1 p a c (by omega) h2 h3)
    · exact .inr (mem_biUnion (h1 p a n le_rfl h2 fun i hi => h3 i (by omega)) (h3 n (by omega)))

/-- The points of all paths of length `l` that meet a given path form a finite set. -/
theorem finite_meeting (hfin : ∀ x, (G.neighborSet x).Finite) (p : ℕ → X) (l : ℕ) :
    ∃ C : Set X, C.Finite ∧ ∀ p', GPath G p' l → (∃ i ≤ l, ∃ j ≤ l, p i = p' j) → ∀ k ≤ l, p' k ∈ C := by
  obtain ⟨C, hC, h1⟩ := finite_walks hfin ((finite_Iic l).image p) l
  refine ⟨C, hC, fun p' hp' ⟨i, hi, j, hj, e⟩ k hk => ?_⟩
  have h2 : p' j ∈ p '' Iic l := e ▸ mem_image_of_mem p hi
  rcases le_total j k with h | h
  · have := h1 p' j (k - j) (by omega) h2 fun a ha => hp'.adj (j + a) (by omega)
    rwa [Nat.add_sub_cancel' h] at this
  · -- walk backwards
    have := h1 (fun a => p' (j - a)) 0 (j - k) (by omega) h2 fun a ha => by
      have h3 := (hp'.adj (j - (a + 1)) (by omega)).symm
      rw [show j - (a + 1) + 1 = j - a by omega] at h3
      simpa using h3
    simpa [Nat.sub_sub_self h] using this

/-- Two different points are separated by one of the conditions. -/
theorem exists_separating (hφ : Injective φ) {x y : X} (h : x ≠ y) :
    ∃ t : ℚ × Bool, (φ x < t.1 ↔ t.2 = true) ∧ ¬(φ y < t.1 ↔ t.2 = true) := by
  rcases lt_or_gt_of_ne (hφ.ne h) with h | h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact ⟨(q, true), by simpa using h1, by simpa using h2.le⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact ⟨(q, false), by simpa using h2.le, by simpa using h1⟩

/-- Every path of length `l` belongs to one of the sets `Turn G φ l w`. -/
theorem exists_turn (hφ : Injective φ) (hfin : ∀ x, (G.neighborSet x).Finite) (hp : GPath G p l) : ∃ w, p ∈ Turn G φ l w := by
  classical
  obtain ⟨C, hC, h1⟩ := finite_meeting hfin p l
  -- one condition for each place `i` and each point of `C` different from `p i`
  have h2 : ∀ i y, ∃ t : ℚ × Bool, (φ (p i) < t.1 ↔ t.2 = true) ∧ (p i ≠ y → ¬(φ y < t.1 ↔ t.2 = true)) := fun i y => by
    by_cases h : p i = y
    · obtain ⟨q, hq⟩ := exists_rat_gt (φ (p i))
      exact ⟨(q, true), by simpa using hq, fun h' => absurd h h'⟩
    · obtain ⟨t, h3, h4⟩ := exists_separating hφ h
      exact ⟨t, h3, fun _ => h4⟩
  choose t ht1 ht2 using h2
  let w : List (ℕ × ℚ × Bool) := ((Finset.range (l + 1)) ×ˢ hC.toFinset).toList.map fun q => (q.1, t q.1 q.2)
  refine ⟨w, hp, fun s hs => ?_, fun p' hp' hmeet hbox i hi => ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hs
    exact fun _ => ht1 q.1 q.2
  · by_contra hne
    refine ht2 i (p' i) hne (hbox (i, t i (p' i)) (List.mem_map.2 ⟨(i, p' i), ?_, rfl⟩) hi)
    exact Finset.mem_toList.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hC.mem_toFinset.2 (h1 p' hp' hmeet i hi)⟩)

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ}

theorem GPath.rel (hG : R.IsGraph G) (h : GPath G p l) {i : ℕ} (hi : i ≤ l) : R.r (p 0) (p i) := by
  induction i with
  | zero => exact R.refl _
  | succ i ih => exact R.equiv.trans (ih (by omega)) (hG.rel (h.adj i (by omega)))

theorem measurable_box (hφm : Measurable φ) : Measurable fun p : ℕ → X => p ∈ Box φ l w := by
  refine Measurable.forall fun t => measurable_const.imp (measurable_const.imp (Measurable.iff ?_ measurable_const))
  exact measurableSet_setOfPred.1 (measurableSet_lt (hφm.comp (measurable_pi_apply t.1)) measurable_const)

variable [MeasurableEq X]

theorem measurable_gpath (hG : R.IsGraph G) : Measurable fun p : ℕ → X => GPath G p l := by
  have h : (fun p : ℕ → X => GPath G p l) =
      fun p => (∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j) ∧ ∀ i < l, G.Adj (p i) (p (i + 1)) :=
    funext fun p => propext ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h]
  refine Measurable.and ?_ ?_
  · exact Measurable.forall fun i => measurable_const.imp (Measurable.forall fun j => measurable_const.imp
      (((measurable_pi_apply i).eq (measurable_pi_apply j)).imp measurable_const))
  · have h1 : ∀ i, Measurable fun p : ℕ → X => p i := measurable_pi_apply
    exact Measurable.forall fun i => measurable_const.imp (hG.measurable.comp ((h1 i).prodMk (h1 (i + 1))))

/-- The set `Turn G φ l w` is a Borel set of sequences. -/
theorem measurable_turn (hG : R.IsGraph G) (hφm : Measurable φ) : Measurable fun p : ℕ → X => p ∈ Turn G φ l w := by
  have h : (fun p : ℕ → X => p ∈ Turn G φ l w) = fun p => GPath G p l ∧ p ∈ Box φ l w ∧
      ¬∃ p' : ℕ → X, (∀ i ≤ l, R.r (p 0) (p' i)) ∧ (GPath G p' l ∧ (∃ i, i ≤ l ∧ ∃ j, j ≤ l ∧ p i = p' j) ∧
        p' ∈ Box φ l w ∧ ¬∀ i ≤ l, p i = p' i) := by
    funext p
    refine propext (and_congr_right fun hp => and_congr_right fun _ => ?_)
    constructor
    · rintro h1 ⟨p', -, h2, h3, h4, h5⟩
      exact h5 (h1 p' h2 h3 h4)
    · intro h1 p' h2 h3 h4
      by_contra h5
      obtain ⟨i, hi, j, hj, e⟩ := h3
      refine h1 ⟨p', fun k hk => ?_, h2, ⟨i, hi, j, hj, e⟩, h4, h5⟩
      exact R.trans (hp.rel hG hi) (e ▸ R.trans (R.symm (h2.rel hG hj)) (h2.rel hG hk))
  rw [h]
  have h1 : ∀ i, Measurable fun q : (ℕ → X) × (ℕ → X) => q.1 i := fun i => (measurable_pi_apply i).comp measurable_fst
  have h2 : ∀ i, Measurable fun q : (ℕ → X) × (ℕ → X) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  refine (measurable_gpath hG).and ((measurable_box hφm).and (Measurable.not ?_))
  refine R.measurable_exists_path l (measurable_pi_apply 0) (Q := fun (p : ℕ → X) p' => GPath G p' l ∧
    (∃ i, i ≤ l ∧ ∃ j, j ≤ l ∧ p i = p' j) ∧ p' ∈ Box φ l w ∧ ¬∀ i ≤ l, p i = p' i) ?_ ?_
  · refine ((measurable_gpath hG).comp measurable_snd).and (Measurable.and ?_ (Measurable.and ?_ (Measurable.not ?_)))
    · exact Measurable.exists fun i => measurable_const.and (Measurable.exists fun j => measurable_const.and ((h1 i).eq (h2 j)))
    · exact (measurable_box hφm).comp measurable_snd
    · exact Measurable.forall fun i => measurable_const.imp ((h1 i).eq (h2 i))
  · rintro p p' p'' h3 ⟨h4, ⟨i, hi, j, hj, e⟩, h5, h6⟩
    refine ⟨h4.congr h3, ⟨i, hi, j, hj, e.trans (h3 j hj)⟩, fun t ht htl => by rw [← h3 _ htl]; exact h5 t ht htl, fun h7 => h6 ?_⟩
    exact fun i hi => (h7 i hi).trans (h3 i hi).symm

end Measurable

end Paper10
