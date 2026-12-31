import Paper10.Defs
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: points at bounded distance (proof of Proposition 10, comparison of two sets)

`ball G n x` is the set of all points at distance at most `n` from `x`. In a locally finite graph the points near a set of small measure
form a set of small measure (`small_neighborhood`).
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} {G : SimpleGraph X} {A K : Set X} {x y z : X} {n k : ℕ}

/-- The points at distance at most `n` from `x`. -/
def ball (G : SimpleGraph X) : ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => ball G n x ∪ {z | ∃ y ∈ ball G n x, G.Adj y z}

theorem mem_ball_self : x ∈ ball G n x := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact .inl ih

theorem ball_mono (h : n ≤ k) : ball G n x ⊆ ball G k x := by
  induction k, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih => exact ih.trans subset_union_left

theorem mem_ball_one (h : G.Adj x y) : y ∈ ball G 1 x := .inr ⟨x, rfl, h⟩

/-- The triangle inequality. -/
theorem ball_trans (h : y ∈ ball G n x) (h' : z ∈ ball G k y) : z ∈ ball G (n + k) x := by
  induction k generalizing z with
  | zero => rw [ball, mem_singleton_iff] at h'; rw [h']; exact h
  | succ k ih =>
    rcases h' with h' | ⟨w, hw, e⟩
    · exact .inl (ih h')
    · exact .inr ⟨w, ih hw, e⟩

theorem ball_symm (h : y ∈ ball G n x) : x ∈ ball G n y := by
  induction n generalizing y with
  | zero => rw [ball, mem_singleton_iff] at h ⊢; exact h.symm
  | succ n ih =>
    rcases h with h | ⟨w, hw, e⟩
    · exact .inl (ih h)
    · have h1 := ball_trans (mem_ball_one e.symm) (ih hw)
      rwa [Nat.add_comm] at h1

theorem finite_ball (hfin : ∀ x, (G.neighborSet x).Finite) : (ball G n x).Finite := by
  induction n with
  | zero => exact finite_singleton x
  | succ n ih =>
    refine ih.union ((ih.biUnion fun y _ => hfin y).subset ?_)
    rintro z ⟨y, hy, e⟩
    exact mem_biUnion hy e

/-- A finite component with at most `n + 1` vertices lies in the ball of radius `n` about each of its points. -/
theorem comp_subset_ball (hfin : (comp G A x).Finite) (hx : x ∉ A) (hn : (comp G A x).ncard ≤ n + 1) : comp G A x ⊆ ball G n x := by
  have h1 : ∀ k, comp G A x ⊆ ball G k x ∨ k + 1 ≤ (ball G k x ∩ comp G A x).ncard := by
    intro k
    induction k with
    | zero =>
      refine .inr ?_
      have h2 : ball G 0 x ∩ comp G A x = {x} := by
        ext y; exact ⟨fun h => h.1, fun h => ⟨h, by rw [mem_singleton_iff.1 h]; exact mem_comp_self⟩⟩
      rw [h2, ncard_singleton]
    | succ k ih =>
      rcases ih with ih | ih
      · exact .inl (ih.trans (ball_mono (Nat.le_succ k)))
      by_cases h2 : comp G A x ⊆ ball G k x
      · exact .inl (h2.trans (ball_mono (Nat.le_succ k)))
      -- otherwise an edge leads to a new point
      obtain ⟨y, hy, z, e, hzA, hz⟩ : ∃ y ∈ ball G k x ∩ comp G A x, ∃ z, G.Adj y z ∧ z ∉ A ∧ z ∉ ball G k x ∩ comp G A x := by
        by_contra hcon
        push Not at hcon
        exact h2 ((comp_subset_of_closed (K := ball G k x ∩ comp G A x) ⟨mem_ball_self, mem_comp_self⟩ hcon).trans inter_subset_left)
      have hzK : z ∈ comp G A x := (adj_comp hx hy.2 e).resolve_left hzA
      refine .inr ?_
      have h3 : insert z (ball G k x ∩ comp G A x) ⊆ ball G (k + 1) x ∩ comp G A x :=
        insert_subset ⟨.inr ⟨y, hy.1, e⟩, hzK⟩ (inter_subset_inter_left _ (ball_mono (Nat.le_succ k)))
      have h4 := ncard_le_ncard h3 (hfin.subset inter_subset_right)
      rw [ncard_insert_of_notMem hz (hfin.subset inter_subset_right)] at h4
      omega
  rcases h1 n with h2 | h2
  · exact h2
  · have h3 := eq_of_subset_of_ncard_le (inter_subset_right : ball G n x ∩ comp G A x ⊆ comp G A x) (hn.trans h2) hfin
    rw [← h3]; exact inter_subset_left

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ}

theorem rel_of_mem_ball (hG : R.IsGraph G) (h : y ∈ ball G n x) : R.r x y := by
  induction n generalizing y with
  | zero => rw [ball, mem_singleton_iff] at h; rw [h]; exact R.refl x
  | succ n ih =>
    rcases h with h | ⟨w, hw, e⟩
    · exact ih h
    · exact R.trans (ih hw) (hG.rel e)

variable [MeasurableEq X]

theorem measurable_ball (hG : R.IsGraph G) : Measurable fun q : X × X => q.2 ∈ ball G n q.1 := by
  induction n with
  | zero => exact measurable_snd.eq measurable_fst
  | succ n ih =>
    have h : (fun q : X × X => q.2 ∈ ball G (n + 1) q.1) =
        fun q => q.2 ∈ ball G n q.1 ∨ ∃ y, R.r q.1 y ∧ (y ∈ ball G n q.1 ∧ G.Adj y q.2) := by
      funext q
      refine propext (or_congr Iff.rfl ⟨fun ⟨y, hy, e⟩ => ⟨y, rel_of_mem_ball hG hy, hy, e⟩, fun ⟨y, _, hy, e⟩ => ⟨y, hy, e⟩⟩)
    rw [h]
    refine ih.or (R.measurable_exists (Q := fun (q : X × X) y => y ∈ ball G n q.1 ∧ G.Adj y q.2) measurable_fst ?_)
    exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).and
      (hG.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-- The points at distance at most `n` from a set `Z`. -/
def nbhd (G : SimpleGraph X) (n : ℕ) (Z : Set X) : Set X := {x | ∃ z ∈ Z, z ∈ ball G n x}

theorem measurableSet_nbhd (hG : R.IsGraph G) {Z : Set X} (hZ : MeasurableSet Z) : MeasurableSet (nbhd G n Z) := by
  have h : nbhd G n Z = {x | ∃ z, R.r x z ∧ (z ∈ Z ∧ z ∈ ball G n x)} := by
    ext x; exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, rel_of_mem_ball hG h2, h1, h2⟩, fun ⟨z, _, h1, h2⟩ => ⟨z, h1, h2⟩⟩
  rw [h]
  exact (R.measurable_exists (Q := fun x z => z ∈ Z ∧ z ∈ ball G n x) measurable_id
    ((hZ.mem.comp measurable_snd).and (measurable_ball hG))).setOf

/-- **Neighborhoods of small sets.** The points at distance at most `n` from a set of small measure form a set of small measure. -/
theorem small_neighborhood [IsFiniteMeasure μ] (hG : R.IsGraph G) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ Z, MeasurableSet Z → μ.real Z ≤ θ → μ.real (nbhd G n Z) ≤ ε := by
  have hm : Measurable fun x => ((ball G (n + n) x).encard : ℝ≥0∞) :=
    R.measurable_encard measurable_id (measurable_ball hG) fun _ _ h => rel_of_mem_ball hG h
  -- the points with many points at distance at most `2n`
  let W : ℕ → Set X := fun D => {x | (D : ℝ≥0∞) < (ball G (n + n) x).encard}
  have hWm : ∀ D, MeasurableSet (W D) := fun D => measurableSet_lt measurable_const hm
  obtain ⟨D, hD⟩ : ∃ D, μ.real (W D) < ε / 2 := by
    have h2 : ⋂ D, W D = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h3 : ((ball G (n + n) x).ncard : ℝ≥0∞) < (ball G (n + n) x).encard := mem_iInter.1 hx _
      rw [← (finite_ball hG.finite).cast_ncard_eq] at h3
      exact absurd h3 (lt_irrefl _)
    have h3 := tendsto_measure_iInter_atTop (μ := μ) (s := W) (fun D => (hWm D).nullMeasurableSet)
      (fun D D' h x (hx : (D' : ℝ≥0∞) < _) => lt_of_le_of_lt (by exact_mod_cast h) hx) ⟨0, by finiteness⟩
    rw [h2, measure_empty] at h3
    have h4 := (ENNReal.tendsto_toReal (by finiteness)).comp h3
    rw [ENNReal.toReal_zero] at h4
    exact (h4.eventually_lt_const (by positivity)).exists
  refine ⟨ε / (2 * (D + 1)), by positivity, fun Z hZ hZθ => ?_⟩
  -- every other point of the neighborhood sends mass to the points of `Z` near it
  have h1 : μ (nbhd G n Z \ W D) ≤ D * μ Z := by
    have h2 := R.mul_measure_le (S := fun x z => z ∈ ball G n x) (measurable_ball hG) (fun _ _ h => rel_of_mem_ball hG h)
      ((measurableSet_nbhd (n := n) hG hZ).diff (hWm D)) hZ (a := 1) (b := D) ?_ ?_
    · rwa [one_mul] at h2
    · rintro x ⟨⟨z, hz, hxz⟩, -⟩
      have h3 : (1 : ℕ∞) ≤ {y | y ∈ ball G n x ∧ y ∈ Z}.encard := one_le_encard_iff_nonempty.2 ⟨z, hxz, hz⟩
      exact_mod_cast ENat.toENNReal_le.2 h3
    · intro z hz
      rcases {x | z ∈ ball G n x ∧ x ∈ nbhd G n Z \ W D}.eq_empty_or_nonempty with h3 | ⟨x, hx, -, hxW⟩
      · rw [h3, encard_empty]; exact zero_le
      · have h4 : {x | z ∈ ball G n x ∧ x ∈ nbhd G n Z \ W D} ⊆ ball G (n + n) x := fun w hw => ball_trans hx (ball_symm hw.1)
        exact (ENat.toENNReal_le.2 (encard_le_encard h4)).trans (not_lt.1 hxW)
  have h2 : μ.real (nbhd G n Z \ W D) ≤ D * μ.real Z := by
    have h3 := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  have h3 : μ.real (nbhd G n Z) ≤ μ.real (nbhd G n Z \ W D) + μ.real (W D) := by
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_cases h : x ∈ W D
    exacts [.inr h, .inl ⟨hx, h⟩]
  have h4 : (D : ℝ) * μ.real Z ≤ ε / 2 := by
    calc (D : ℝ) * μ.real Z ≤ (D + 1) * (ε / (2 * (D + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

end Measurable

end Paper10
