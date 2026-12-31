import Paper5.ExteriorZero
import Paper5.ExteriorLower

/-! # The first retained stage without any prescriptions -/

noncomputable section
namespace Paper5.Exterior
open Classical

variable {G : Type} [Group G] {k : ℕ} (d : Basis G k)

def binary : Reduction.Stage d.S k 1 where
  carrier := {w | ∀ v i, (w.val v (d.pos i)).val = 0 ∨ (w.val v (d.pos i)).val = 1}
  smul_mem' := fun g _ h x i => h (g⁻¹*x) i

theorem binary_closed : IsClosed (binary d : Set (Reduction.Space d.S k 1)) := by
  change IsClosed {w : FlowSpace d.S (k : ℤ) 1 |
    ∀ v i, (w.val v (d.pos i)).val = 0 ∨ (w.val v (d.pos i)).val = 1}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_iInter fun i => ?_
  have h : Continuous (fun w : FlowSpace d.S (k : ℤ) 1 => (w.val v (d.pos i)).val) :=
    continuous_subtypeVal.comp ((continuous_apply _).comp (FlowSpace.continuous_at_vertex _))
  exact (isClosed_discrete {z : ℤ | z = 0 ∨ z = 1}).preimage h

theorem binary_accepted (hk : 2 ≤ k) : (blank d hk).accepted (binary d) :=
  fun _ _ h _ => h

theorem initial_stage [Countable G] [Infinite G] (hk : 2 ≤ k) :
    (binary d : Set (Reduction.Space d.S k 1)).Nonempty ∧
      k ∣ period G (binary d × ColorSpace G) :=
  (blank d hk).stage (binary_accepted d hk)

end Paper5.Exterior
