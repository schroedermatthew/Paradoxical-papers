import Paper6.UniqueLifts

/-! # The unique minimal subset of the product over the marked factor (§11)
A point of the larger product may have different labels in its two coordinates.
Every nonempty closed invariant subset nevertheless contains the image of Y. -/
namespace Paper6
open Set Function
variable {Γ A B Y R : Type} [Group Γ] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace Y] [TopologicalSpace R] [MulAction Γ A] [MulAction Γ B]
  [MulAction Γ R] [MulAction Γ Y] [MulAction.IsMinimal Γ R]
  [CompactSpace A] [CompactSpace B] [CompactSpace Y] [T2Space R]

/-- A nonempty compact invariant set in a minimal Hausdorff space is the whole space. -/
theorem covers {K : Set R} (c : IsCompact K) (ne : K.Nonempty)
    (inv : ∀ (g : Γ) x, x ∈ K → g • x ∈ K) : K = univ := by
  obtain ⟨x,hx⟩ := ne
  have sub : MulAction.orbit Γ x ⊆ K := by
    rintro _ ⟨g,rfl⟩
    exact inv g x hx
  exact eq_univ_of_forall fun y => closure_minimal sub c.isClosed (MulAction.dense_orbit Γ x y)

/-- §11. Every nonempty closed invariant subset contains the common image.
Applied to the image itself this gives minimality and uniqueness. -/
theorem minimal_image (p : C(A,R)) (q : C(B,R))
    (ep : ∀ (g : Γ) x, p (g • x) = g • p x)
    (l : C(Y,A)) (r : C(Y,B)) (base : ∀ y, p (l y) = q (r y))
    (el : ∀ (g : Γ) y, l (g • y) = g • l y) (er : ∀ (g : Γ) y, r (g • y) = g • r y)
    (D : Set R) (dense : Dense ((p ∘ l) ⁻¹' D))
    (left : ∀ x y, p x ∈ D → p x = p y → x = y)
    (right : ∀ x y, q x ∈ D → q x = q y → x = y) [Nonempty Y]
    [T2Space A] [T2Space B] :
    let M := range fun y => (l y,r y)
    M.Nonempty ∧ IsClosed M ∧ (∀ z ∈ M, p z.1 = q z.2) ∧
      (∀ (g : Γ) z, z ∈ M → g • z ∈ M) ∧
      ∀ K : Set (A × B), K.Nonempty → IsClosed K → (∀ z ∈ K, p z.1 = q z.2) →
        (∀ (g : Γ) z, z ∈ K → g • z ∈ K) → M ⊆ K := by
  intro M
  have cont := l.continuous.prodMk r.continuous
  refine ⟨range_nonempty _,(isCompact_range cont).isClosed,?_,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact base y
  · rintro g _ ⟨y,rfl⟩
    exact ⟨g • y,Prod.ext (el g y) (er g y)⟩
  intro K ne cl sub inv
  let f : A × B → R := fun z => p z.1
  have full : f '' K = univ := by
    apply covers (Γ := Γ) (cl.isCompact.image (p.continuous.comp continuous_fst)) (ne.image f)
    rintro g _ ⟨z,hz,rfl⟩
    exact ⟨g • z,inv g z hz,ep g z.1⟩
  have lifts : ((p ∘ l) ⁻¹' D) ⊆ (fun y => (l y,r y)) ⁻¹' K := by
    intro y hy
    obtain ⟨⟨a,b⟩,hk,h⟩ := show p (l y) ∈ f '' K by rw [full]; trivial
    have lEq := left (l y) a hy h.symm
    have rEq := right (r y) b ((base y) ▸ (show p (l y) ∈ D from hy))
      ((base y).symm.trans (h.symm.trans (sub _ hk)))
    exact show (l y,r y) ∈ K by rwa [lEq,rEq]
  rintro _ ⟨y,rfl⟩
  exact closure_minimal lifts (cl.preimage cont) (dense y)

end Paper6
