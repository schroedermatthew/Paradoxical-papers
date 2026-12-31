import Paper6.CaseII
import Paper6.FlowEquations

/-! # Partial divergence and the rank sum (§10.4)
The input to the divisibility test is derived from the fixed and arrow
coordinates of one copy of the partial assignment. -/

namespace Paper6.Lift.Residual
open Paper5 Paper5.Exterior Paper6.Ray Paper6.Flow

variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {K : C → ℕ} [∀ c, NeZero (K c)]
  {m h q n ℓ : ℕ} {d : Basis Γ m} (R : Residual X d K h q)

/-- The residual class for (k,p) is kp times the class of the unit. -/
theorem background (A : Graph Γ X n ℓ) (c : C)
    (f : Fin (K c) → Index m → C(X,ℤ)) (a : Fin (K c) → Fin n → C(X,ℤ))
    (residual : ∀ i x, R.r ⟨c,ZMod.finEquiv (K c) i⟩ x =
      R.p c - layerDiv A d.pos f a i x) :
    (∑ i, R.r ⟨c,i⟩) - ((K c : ℤ) * R.p c) • 1 ∈ differences Γ X := by
  obtain ⟨u,hu,e⟩ := equation11_layers A d.pos f a
  have eq : (∑ i, R.r ⟨c,i⟩) - ((K c : ℤ) * R.p c) • 1 = -u := by
    rw [← Equiv.sum_comp (ZMod.finEquiv (K c)).toEquiv (fun i => R.r ⟨c,i⟩)]
    ext x
    simp only [sub_apply,sum_apply,neg_apply,e]
    change (∑ i, R.r ⟨c,ZMod.finEquiv (K c) i⟩ x) - _ = _
    simp [residual,Finset.sum_sub_distrib]
  rw [eq]
  exact (differences Γ X).neg_mem hu

/-- At every root the end bits add the missing divergence to the partial flow. -/
theorem filled [Fintype C] (A : Graph Γ X n ℓ) (c : C)
    (f : Fin (K c) → Index m → C(X,ℤ)) (a : Fin (K c) → Fin n → C(X,ℤ))
    (residual : ∀ i x, R.r ⟨c,ZMod.finEquiv (K c) i⟩ x =
      R.p c - layerDiv A d.pos f a i x)
    (z : R.selection.hyp.family.Whole) (i : Fin (K c)) :
    let G := R.selection.hyp.family
    let v : Paper5.Grove.V Γ (Layers K) := ⟨1,⟨c,ZMod.finEquiv (K c) i⟩⟩
    layerDiv A d.pos f a i (G.stopProj z.val) +
      ∑ w ∈ G.nbr v, (G.bit (v,w) z.val - G.bit (w,v) z.val) = R.p c := by
  intro G v
  have e := R.end_balance z ⟨c,ZMod.finEquiv (K c) i⟩
  dsimp only at e
  rw [e,residual,add_sub_cancel]

end Paper6.Lift.Residual
