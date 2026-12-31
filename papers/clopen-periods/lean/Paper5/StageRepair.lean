import Paper5.StageAdvance
import Paper5.ShapeFinish
import Paper5.AllPeriods

/-!
# The one-ended branch of Theorem D

Inserting the new shape at arbitrarily widely separated sites preserves
all older tests. Each resulting stage still admits an equivariant map
from the initial model, giving the period lower bound on the product.
-/
noncomputable section
namespace Paper5
open Paper1 Reduction Reduction.Shapes

variable {G : Type} [Group G] [Countable G]

theorem repair_stages (G : Type) [Group G] [Countable G] : RepairStages G := by
  intro _ Z _ _ _ _ hf k _ _ S H p hi
  obtain ⟨D⟩ := metric S
  let l := ((k : ℝ) + H)/2
  have room : (k : ℝ) < H := by exact_mod_cast hi.room
  have e : 2*l = k + (H : ℝ) := by unfold l; ring
  have kl : (k : ℝ) < l := by linarith
  have pos : 0 < l := (Nat.cast_nonneg _).trans_lt kl
  refine ⟨retained Z D l,retained_initial D hi kl,retained_advances hi.graph kl e ?_,
    fun _ hy => retained_map (by have := hi.room; omega) hi.graph hy⟩
  intro J F n A a hr hh ha hl
  exact Shapes.step hf hi.graph hr hh ha hl pos (by linarith)

/-- Theorem D for countable nonamenable groups without a rank-two free subgroup. -/
theorem theoremD_noFree (hg : ¬IsAmenable G) (hn : NoFree G) (k : ℕ) :
    Model G k ∧ (0 < k → Subshift G k) := by
  have : Infinite G := Reduction.infinite hg
  by_cases hz : k = 0
  · subst k
    exact ⟨infinite_model G,fun hk => (Nat.lt_irrefl _ hk).elim⟩
  have h : BasePair G k := by
    by_cases h1 : k = 1
    · exact h1.symm ▸ base_one hg
    exact repair_base hg hn (theoremB hg) (repair_stages G) (by omega)
  exact ⟨h.model,fun _ => h.subshift⟩

end Paper5
