import OccasionalBounds.Sample

/-! # §5. Equivalence with convergence of the displayed supremum -/

open Filter Topology
open scoped Classical
noncomputable section
namespace OccasionalBounds
variable {G : Type} [Group G]

def error (u : Sample G) (h : G) (A : G → Prop) :=
  |u.mass (fun g => A (g*h)) - u.mass A|

theorem error_bounded (u : Sample G) (h : G) : BddAbove (Set.range (error u h)) := by
  have b (A : G → Prop) : 0 ≤ u.mass A ∧ u.mass A ≤ 1 := by
    unfold Sample.mass
    constructor
    · exact Finset.sum_nonneg fun i _ => by split; exacts [u.pos i,le_rfl]
    · rw [← u.total]
      exact Finset.sum_le_sum fun i _ => by split; exacts [le_rfl,u.pos i]
  refine ⟨1,?_⟩
  rintro _ ⟨A,rfl⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [(b A).1,(b (fun g => A (g*h))).2],
    by linarith [(b A).2,(b (fun g => A (g*h))).1]⟩

theorem rightReiter_iff (μ : ℕ → Sample G) :
    RightReiter μ ↔ ∀ h, Tendsto (fun j => ⨆ A, error (μ j) h A) atTop (𝓝 0) := by
  constructor
  · intro h g
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun j =>
        ha.trans_le ((abs_nonneg _).trans (le_ciSup (error_bounded (μ j) g) (fun _ => True)))
    · intro a ha
      filter_upwards [h g _ (half_pos ha)] with j hj
      exact lt_of_le_of_lt (ciSup_le fun A => (hj A).le) (half_lt_self ha)
  · intro h g ε he
    filter_upwards [(tendsto_order.mp (h g)).2 ε he] with j hj A
    exact lt_of_le_of_lt (le_ciSup (error_bounded (μ j) g) A) hj

end OccasionalBounds
