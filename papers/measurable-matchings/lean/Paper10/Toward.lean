import Paper10.ForestGrowth
import Paper10.SparseEdges

/-!
# Paper 10: walking toward a Borel set (proof of Proposition 13)

Suppose that every point has distance at most `r` from the Borel set `T`. Then there is a Borel function `q` along the edges that lowers the
distance to `T` by one at every point outside `T` (`exists_toward`). For a maximal Borel set of points at pairwise distances greater than `2 n`
in a four-regular forest we also bound the measure by `(2 / 3) ^ n` (`exists_net`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {T : Set X} {x y : X} {n r : ℕ} {φ : X → ℝ}

/-- A point of the ball of radius `n + 1` lies in the ball of radius `n` about a neighbor of the center, or in the smaller ball. -/
theorem ball_succ_left (h : y ∈ ball G (n + 1) x) : y ∈ ball G n x ∨ ∃ z, G.Adj x z ∧ y ∈ ball G n z := by
  induction n generalizing y with
  | zero =>
    rcases h with h | ⟨z, hz, e⟩
    · exact .inl h
    · rw [show z = x from hz] at e; exact .inr ⟨y, e, rfl⟩
  | succ n ih =>
    rcases h with h | ⟨z, hz, e⟩
    · exact .inl h
    · rcases ih hz with h1 | ⟨z', e', h1⟩
      · exact .inl (.inr ⟨z, h1, e⟩)
      · exact .inr ⟨z', e', .inr ⟨z, h1, e⟩⟩

section Distance

variable (hT : ∀ x, ∃ y ∈ T, y ∈ ball G r x)
include hT

theorem exists_dist (x : X) : ∃ k, ∃ y ∈ T, y ∈ ball G k x := ⟨r, hT x⟩

open Classical in
/-- The distance to `T`. -/
noncomputable def distTo (x : X) : ℕ := Nat.find (exists_dist hT x)

theorem distTo_le (x : X) : distTo hT x ≤ r := by classical exact Nat.find_min' _ (hT x)

theorem distTo_spec (x : X) : ∃ y ∈ T, y ∈ ball G (distTo hT x) x := by classical exact Nat.find_spec (exists_dist hT x)

theorem distTo_le_of (h : ∃ y ∈ T, y ∈ ball G n x) : distTo hT x ≤ n := by classical exact Nat.find_min' _ h

theorem distTo_eq_zero (h : distTo hT x = 0) : x ∈ T := by
  obtain ⟨y, hy, h1⟩ := distTo_spec hT x
  rw [h] at h1; rwa [show y = x from h1] at hy

/-- The distances of neighbors differ by at most one. -/
theorem distTo_le_succ (e : G.Adj x y) : distTo hT x ≤ distTo hT y + 1 := by
  obtain ⟨z, hz, h1⟩ := distTo_spec hT y
  refine distTo_le_of hT ⟨z, hz, ?_⟩
  rw [Nat.add_comm]; exact ball_trans (mem_ball_one e) h1

/-- Every point outside `T` has a neighbor that is closer to `T`. -/
theorem exists_closer (h : distTo hT x ≠ 0) : ∃ y, G.Adj x y ∧ distTo hT y + 1 = distTo hT x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  obtain ⟨z, hz, h1⟩ := distTo_spec hT x
  rw [hk] at h1
  rcases ball_succ_left h1 with h2 | ⟨y, e, h2⟩
  · have := distTo_le_of hT ⟨z, hz, h2⟩; omega
  · refine ⟨y, e, ?_⟩
    have h3 := distTo_le_of hT ⟨z, hz, h2⟩
    have h4 := distTo_le_succ hT e
    omega

/-- After `k` steps the distance is lower by `k`. -/
theorem distTo_iterate {q : X → X} (hq : ∀ x, distTo hT x ≠ 0 → distTo hT (q x) + 1 = distTo hT x) {k : ℕ} (hk : k ≤ distTo hT x) :
    distTo hT (q^[k] x) + k = distTo hT x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hq (q^[k] x) (by omega)
    rw [iterate_succ_apply']; omega

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X]

theorem measurable_distTo (hG : R.IsGraph G) (hTm : MeasurableSet T) : Measurable (distTo hT) := by
  classical
  refine measurable_find _ fun k => ?_
  have h : {x | ∃ y ∈ T, y ∈ ball G k x} = {x | ∃ y, R.r x y ∧ (y ∈ T ∧ y ∈ ball G k x)} := by
    ext x; exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, rel_of_mem_ball hG h2, h1, h2⟩, fun ⟨y, _, h⟩ => ⟨y, h⟩⟩
  rw [h]
  exact (R.measurable_exists measurable_id ((hTm.mem.comp measurable_snd).and (measurable_ball hG))).setOf

/-- **Walking toward `T`.** There is a Borel function along the edges that lowers the distance to `T` by one at every point outside `T`. -/
theorem exists_toward (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hTm : MeasurableSet T)
    (hne : ∀ x, (G.neighborSet x).Nonempty) :
    ∃ q : X → X, Measurable q ∧ ∀ x, G.Adj x (q x) ∧ (distTo hT x ≠ 0 → distTo hT (q x) + 1 = distTo hT x) := by
  have hm := measurable_distTo hT hG hTm
  refine exists_neighbor_of (Q := fun x y => distTo hT x ≠ 0 → distTo hT y + 1 = distTo hT x) hG hφ hφm ?_ fun x => ?_
  · have h1 : Measurable fun q : X × X => distTo hT q.1 := hm.comp measurable_fst
    have h2 : Measurable fun q : X × X => distTo hT q.2 := hm.comp measurable_snd
    exact ((h1.eq measurable_const).not).imp ((h2.add_const 1).eq h1)
  · by_cases h : distTo hT x = 0
    · obtain ⟨y, hy⟩ := hne x; exact ⟨y, hy, fun h' => absurd h h'⟩
    · obtain ⟨y, e, h1⟩ := exists_closer hT h; exact ⟨y, e, fun _ => h1⟩

end Distance

/-- **Nets.** In a four-regular forest there is a Borel set `T` such that every point has distance at most `2 n` from `T`, and the measure of
`T` is at most `(2 / 3) ^ n`. -/
theorem exists_net [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] [IsProbabilityMeasure μ] (hG : R.IsGraph G)
    (hφ : Injective φ) (hφm : Measurable φ) (hac : G.IsAcyclic) (hreg : ∀ x, (G.neighborSet x).ncard = 4) (n : ℕ) :
    ∃ T, MeasurableSet T ∧ (∀ x, ∃ y ∈ T, y ∈ ball G (2 * n) x) ∧ μ.real T ≤ (2 / 3) ^ n := by
  obtain ⟨T, hT, h1, h2⟩ := exists_maximal_independent (isGraph_distGraph hG (2 * n)) hφ hφm
  refine ⟨T, hT, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ T
    · exact ⟨x, hx, mem_ball_self⟩
    · obtain ⟨y, hy, e⟩ := h2 x hx; exact ⟨y, hy, e.2⟩
  · -- the balls of radius `n` about the points of `T` are disjoint
    have hpow : ∀ x, (3 : ℝ) ^ n ≤ 2 ^ n * (ball G n x).ncard := fun x => by exact_mod_cast ball_growth hac hG.finite hreg n x
    have h3 : ((3 ^ n : ℕ) : ℝ≥0∞) * μ T ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * μ univ := by
      have h4 := R.mul_measure_le (S := fun x y => y ∈ ball G n x) (measurable_ball hG) (fun x y h => rel_of_mem_ball hG h) hT
        MeasurableSet.univ (a := ((3 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)) (b := 1) (fun x _ => ?_) fun y _ => ?_
      · rw [one_mul] at h4
        calc ((3 ^ n : ℕ) : ℝ≥0∞) * μ T = ((2 ^ n : ℕ) : ℝ≥0∞) * (((3 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) * μ T) := by
              rw [← mul_assoc, ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top _)]
          _ ≤ _ := by gcongr
      · rw [ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _)]
        have h5 : {y | y ∈ ball G n x ∧ y ∈ univ} = ball G n x := by ext y; exact ⟨fun h => h.1, fun h => ⟨h, mem_univ y⟩⟩
        rw [h5, ← (finite_ball hG.finite).cast_ncard_eq, mul_comm]
        exact_mod_cast ball_growth hac hG.finite hreg n x
      · have h5 : {x | y ∈ ball G n x ∧ x ∈ T}.encard ≤ 1 := by
          rw [encard_le_one_iff]
          rintro x x' ⟨h6, h7⟩ ⟨h8, h9⟩
          by_contra hne
          refine h1 x h7 x' h9 ⟨hne, ?_⟩
          rw [two_mul]; exact ball_trans h6 (ball_symm h8)
        exact_mod_cast ENat.toENNReal_le.2 h5
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ univ)) h3
    rw [measure_univ, mul_one, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h4
    push_cast at h4
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]; exact h4

end Paper10
