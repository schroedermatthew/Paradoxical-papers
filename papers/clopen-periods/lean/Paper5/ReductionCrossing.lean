import Paper5.ReductionAmbient

/-! # Condition (34) at the initial stage of §14 -/

namespace Paper5.Reduction
open Classical Cayley Relation
variable {G : Type} [Group G] {S : Finset G}

theorem connected_mem {x y : G} (h : Connected S x y) :
    x⁻¹ * y ∈ Subgroup.closure (S : Set G) := by
  let H := Subgroup.closure (S : Set G)
  induction h with
  | rel x y h =>
    obtain ⟨s,hs,rfl⟩ := h
    rw [inv_mul_cancel_left]
    exact Subgroup.subset_closure hs
  | refl x => rw [inv_mul_cancel]; exact H.one_mem
  | symm x y _ ih => simpa using H.inv_mem ih
  | trans x y z _ _ ih ik => simpa [mul_assoc] using H.mul_mem ih ik

theorem Ambient.crosses (a : Ambient S) {f : G → G → ℤ} {C : ℤ}
    (low : ∀ x, ∀ s ∈ S, f x s < C) : Crosses S C ∅ f := by
  intro v U hu inf other fin
  let H := Subgroup.closure (S : Set G)
  let p : H → G := fun z => v*z.val
  let A := p ⁻¹' U
  have hit (x : G) (h : x ∈ outside S ∅ v) : ∃ z : H, p z = x :=
    ⟨⟨_,connected_mem h.1⟩,mul_inv_cancel_left _ _⟩
  have ai : A.Infinite := by
    intro t
    apply inf
    apply (t.image p).subset
    intro x hx
    obtain ⟨z,rfl⟩ := hit x (hu hx)
    exact ⟨z,hx,rfl⟩
  have ac : Aᶜ.Infinite := by
    intro t
    apply other
    apply (t.image p).subset
    intro x hx
    obtain ⟨z,rfl⟩ := hit x hx.1
    exact ⟨z,hx.2,rfl⟩
  obtain ⟨T,e,ht⟩ := restrict S a.symm a.left
  have inj : Function.Injective p := fun _ _ h => Subtype.ext (mul_left_cancel h)
  have small := (fin.image Prod.fst).preimage inj.injOn
  refine ac ((a.one.finite_or_finite_compl e _ small ?_).resolve_left ai)
  intro x hx s hs n
  have hS := (ht _).mp hs
  have eq : p x * s.val = p (x*s) := mul_assoc _ _ _
  have conn : Connected S v (p x * s.val) :=
    .trans _ _ _ (hu hx).1 (.rel _ _ ⟨_,hS,rfl⟩)
  exact ⟨(p x,s.val),⟨hx,hS,⟨⟨conn,Set.notMem_empty _⟩,fun h => n (show p (x*s) ∈ U by
    rw [← eq]; exact h)⟩,low _ _ hS⟩,rfl⟩

end Paper5.Reduction
