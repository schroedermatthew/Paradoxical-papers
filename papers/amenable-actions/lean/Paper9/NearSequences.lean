import Paper9.OrbitGControl
import Mathlib.Topology.MetricSpace.Defs

/-! §9.3. A neighborhood in (C3) detects both members of each
related pair approaching the center. Failure gives counterexamples
in balls of radius 1/(n+1). -/

open Set Filter Topology
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]

/-- The neighborhood and sequential formulations of (C3) are equivalent. -/
theorem near_iff_sequences (N : Subgroup G) (R : X → X → Prop) :
    Near N R ↔ ∀ (x : X) (z w : ℕ → X),
      (∀ n, R (z n) (w n)) → Tendsto z atTop (𝓝 x) → Tendsto w atTop (𝓝 x) →
        ∀ᶠ n in atTop, ∃ u ∈ N, u • z n = w n := by
  constructor
  · intro h x z w rel hz hw
    obtain ⟨U,hU,ok⟩ := h x
    filter_upwards [hz.eventually (eventually_mem_set.mpr hU),
      hw.eventually (eventually_mem_set.mpr hU)] with n i j using ok _ i _ j (rel n)
  intro h x
  let B (n : ℕ) := Metric.ball x (1 / ((n : ℝ) + 1))
  have basis : (𝓝 x).HasBasis (fun _ => True) B := Metric.nhds_basis_ball_inv_nat_succ
  have conv (v : ℕ → X) (hv : ∀ n, v n ∈ B n) : Tendsto v atTop (𝓝 x) := by
    refine basis.tendsto_right_iff.mpr fun n _ => ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have pos : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    exact Metric.ball_subset_ball (one_div_le_one_div_of_le pos
      (add_le_add_left (Nat.cast_le.mpr hm) 1)) (hv m)
  by_contra fail
  have bad (n : ℕ) : ∃ z w, z ∈ B n ∧ w ∈ B n ∧ R z w ∧ ¬ ∃ u ∈ N, u • z = w := by
    by_contra good
    refine fail ⟨B n,basis.mem_of_mem (i := n) trivial,?_⟩
    intro z i w j r
    exact by_contra fun no => good ⟨z,w,i,j,r,no⟩
  choose z w s using bad
  obtain ⟨n,m⟩ := (h x z w (fun i => (s i).2.2.1)
    (conv z fun i => (s i).1) (conv w fun i => (s i).2.1)).exists
  exact (s n).2.2.2 m

end Paper9.OrbitG
