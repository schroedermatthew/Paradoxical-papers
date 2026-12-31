import Paper6.LiftActualRules

/-! # Reading legal rows over the marked source or the base (§7.1) -/

noncomputable section
namespace Paper6.Lift
open Classical Paper5.Exterior Paper6.Flow Paper6.Board

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [TopologicalSpace Z] [MulAction Γ Z] {m n ℓ : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ) (π : C(Z,B))
  (eqv : ∀ (g : Γ) z, π (g • z) = g • π z)

theorem endpoint_pull (z : Z) (k : ℕ) (v : Γ) (s : (format m n).slot k) :
    endpoint (A.pullback π eqv) d z k v s = endpoint A d (π z) k v s := by
  rcases s with ⟨b,i,j|t⟩
  · rfl
  change (A.pullback π eqv).endAt z v t = A.endAt (π z) v t
  simp only [Graph.endAt,Graph.pullback,eqv]

theorem incoming_pull (z : Z) :
    (A.pullback π eqv).incoming z = A.incoming (π z) := by
  unfold Graph.incoming
  refine Finset.filter_congr fun e _ => ?_
  simp only [Graph.pullback,Graph.source,eqv]

theorem allowed_pull (k : ℕ) (z : Z) (r : Row Γ m n k) (b : Bool) (i : Fin (k+1)) :
    allowed (A.pullback π eqv) d q k b i (z,r) ↔ allowed A d q k b i (π z,r) := by
  have e : (rowGraph (A.pullback π eqv) k).incoming (z,r) =
      (rowGraph A k).incoming (π z,r) := incoming_pull A π eqv z
  unfold allowed layerDiv Graph.div
  rw [e]
  rfl

theorem legal_pull (k : ℕ) (z : Z) (r : Row Γ m n k) :
    legal (A.pullback π eqv) d q z k r ↔ legal A d q (π z) k r := by
  unfold legal
  refine forall_congr' fun g => forall_congr' fun b => forall_congr' fun i => ?_
  change allowed _ _ _ _ _ _ (g • z,g • r) ↔ allowed _ _ _ _ _ _ (g • π z,g • r)
  rw [allowed_pull,eqv]

end Paper6.Lift
