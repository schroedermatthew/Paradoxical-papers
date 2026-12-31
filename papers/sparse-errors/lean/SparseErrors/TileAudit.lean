import SparseErrors.WholeSpace
import SparseErrors.Audit
import SparseErrors.Named

/-! # §3.1. Axiom dependencies and the small-orbit case -/

noncomputable section
namespace SparseErrors
open Set Accounting Tiles
open scoped Classical Pointwise

#print axioms theoremA
#print axioms theoremB
#print axioms Tiles.class_visits
#print axioms Tiles.reserve
#print axioms Tiles.supply
#print axioms Tiles.window_chart
#print axioms Tiles.window_match
#print axioms Tiles.absorb
#print axioms Tiles.partition
#print axioms Tiles.schreier_partition
#print axioms Tiles.et2
#print axioms Tiles.partition_stages
#print axioms Tiles.whole_space

namespace Audit

local instance tileAuditEq : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

#check theoremA one_folner (fun _ => (univ : Set Unit)) rfl (fun _ => MeasurableSet.univ)
#check theoremB one_folner (fun _ => (univ : Set Unit)) rfl (fun _ => MeasurableSet.univ)
#check Tiles.et2 one_folner
#check Tiles.whole_space (X := Unit) one_folner

/-- A one-point orbit satisfies the partition inequality at every scale. -/
example (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, ∃ D : Finset Unit, ∃ u : Approximation Unit D, D ⊆ (insert 1 {1})^n ∧
      ∀ x, k * (edge {1} u x).card < (block u x).card :=
  schreier_partition (X := Unit) one_folner {1} (by simp) k hk

/-- A stronger demand for a nonempty reserve in every cell fails even for
this action. The supply argument needs the lower bound only in orbits
that actually meet the spoiled set. -/
example : ¬ ∃ R : Set Unit, R.Nonempty ∧
    (part (initial Unit Unit) R ()).card = (block (initial Unit Unit) ()).card / 2 := by
  rintro ⟨R,⟨x,hx⟩,h⟩
  let u := initial Unit Unit
  have eq : block u () = {()} := by
    ext y
    rw [mem_block,Finset.mem_singleton]
    exact iff_of_true (by cases y; exact u.eqv.refl _) (Subsingleton.elim ..)
  have p : 0 < (part u R ()).card :=
    Finset.card_pos.mpr ⟨x,(mem_part _ _ _ _).mpr ⟨by simp [eq],hx⟩⟩
  change (part u R ()).card = (block u ()).card / 2 at h
  rw [eq,Finset.card_singleton] at h
  omega

end Audit
end SparseErrors
