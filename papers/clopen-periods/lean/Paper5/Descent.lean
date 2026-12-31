import Paper5.Filtration
import Paper5.Normalization

/-!
# From presentations to divisibility

The proof takes the degree-one presentation and injectivity at the
higher steps as explicit inputs. In particular it does not assume that
the relation in the total space already holds on the base.
-/

noncomputable section
namespace Paper5.Forest
open TopologicalSpace

variable {Γ S Z X Y L E I Q : Type*} [Group Γ]
  [TopologicalSpace S] [MulAction Γ S] [ContinuousConstSMul Γ S]
  [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]
  [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]

theorem reflect_base (π : C(Z,S)) (surj : Function.Surjective π)
    (eqv : ∀ (g : Γ) z, π (g • z) = g • π z) (f : C(S,ℤ))
    (h : baseMap π f ∈ relations (action (Γ := Γ)) (baseMap π).range) :
    f ∈ differences Γ S := by
  have aux : ∀ t ∈ relations (action (Γ := Γ)) (baseMap π).range,
      ∃ b ∈ differences Γ S, baseMap π b = t := by
    intro t ht
    induction ht using AddSubgroup.closure_induction with
    | mem _ hg =>
      obtain ⟨g,_,⟨b,rfl⟩,rfl⟩ := hg
      refine ⟨_,sub_pull_mem g b,?_⟩
      ext z
      change b (π z) - b (g • π z) = b (π z) - b (π (g • z))
      rw [eqv]
    | zero => exact ⟨0,(differences Γ S).zero_mem,map_zero _⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨u,hu,rfl⟩ := hu
      obtain ⟨v,hv,rfl⟩ := hv
      exact ⟨u+v,(differences Γ S).add_mem hu hv,map_add _ _ _⟩
    | neg _ _ hu =>
      obtain ⟨u,hu,rfl⟩ := hu
      exact ⟨-u,(differences Γ S).neg_mem hu,map_neg _ _⟩
  obtain ⟨b,hb,he⟩ := aux _ h
  have he' : b = f := by
    ext x
    obtain ⟨z,rfl⟩ := surj x
    exact DFunLike.congr_fun he z
  rwa [← he']

variable [Fintype L] [CompactSpace Z] [TotallySeparatedSpace (X × Y)]
  [AddCommGroup Q]

/-- The type-k instance of the argument. The space Z includes the Y
coordinate. The edge module Q may restrict coefficients to the clopen
presence sets. The map `rep` extends those coefficients by zero. -/
theorem OrbitEdges.descend_stages (A : OrbitEdges Γ L E X) (k : ℤ)
    (hi : ∀ x l, {v | Relation.EqvGen (A.edge x) (1,l) v}.Infinite)
    (π : C(Z,X × Y)) (surj : Function.Surjective π) (eqv : ∀ (g : Γ) z, π (g • z) = g • π z)
    (p : I → Clopens Z) (sep : ∀ x y, π x = π y → (∀ i, x ∈ p i ↔ y ∈ p i) → x = y)
    (σ : Γ → Q →+ Q) (u : Q →+ C(Z,ℤ)) (d : Chain Γ L (X × Y) →+ Q)
    (rep : Q →+ Chain Γ E (X × Y))
    (comm : ∀ g q, rep (σ g q) = translate g (rep q))
    (inc : ∀ c, A.Boundary c (rep (d c)))
    (vertex : ∀ c, u (d c) = baseMap π (∑ᶠ v, c v * (k • (1 : C(X × Y,ℤ)))))
    (pres : Presentation action σ (stage π p 0) (stage π p 1) u d)
    (step : ∀ n, ∀ x ∈ stage π p (n+1), x ∈ relations (action (Γ := Γ)) (stage π p (n+2)) →
      x ∈ relations (action (Γ := Γ)) (stage π p (n+1)))
    (m : ℤ) (hm : m • (1 : C(Z,ℤ)) ∈ differences Γ Z) : Descended Γ X Y L k m := by
  have hb : m • (1 : C(Z,ℤ)) ∈ stage π p 0 := by
    rw [stage]
    exact ⟨m • (1 : C(X × Y,ℤ)),rfl⟩
  rw [← relations_top] at hm
  have h₁ := first_layer (stage_mono π p) (exhaustive π p sep) step hb hm
  obtain ⟨c,hc,he⟩ := pres.cycle hb h₁
  refine A.descended hi c (rep (d c)) (inc c) ?_ ?_
  · suffices ∀ q ∈ relations σ ⊤, rep q ∈ chainDifferences Γ E (X × Y) from this _ hc
    intro q hq
    induction hq using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨g,t,_,rfl⟩ := h
      rw [map_sub,comm]
      exact AddSubgroup.subset_closure ⟨g,rep t,rfl⟩
    | zero => simp
    | add _ _ _ _ hh hg => rw [map_add]; exact (chainDifferences _ _ _).add_mem hh hg
    | neg _ _ hh => rw [map_neg]; exact (chainDifferences _ _ _).neg_mem hh
  · apply reflect_base π surj eqv
    rw [map_sub]
    rw [stage,vertex] at he
    exact he

end Paper5.Forest
