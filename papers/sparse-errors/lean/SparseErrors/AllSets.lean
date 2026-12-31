import SparseErrors.Theorems

/-! # §5.2. Why the family of prescribed sets has to be chosen first -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


/-- Even the factor-two expansion on every Borel subset rules out every
missed move. This is the final observation in Section 5. -/
theorem all_subsets [MeasurableSingletonClass X] {F : X → X → Prop}
    (sub : ∀ x y, F x y → y ∈ MulAction.orbit G x)
    (test : ∀ A : Set X, MeasurableSet A → ∀ g : G, ∃ L : Finset G,
      ∀ Y : Finset X, ↑Y ⊆ A ∩ errors F {g} → 2 * Y.card ≤ ((L • Y).filter (· ∈ A)).card) :
    ∀ x y, F x y ↔ y ∈ MulAction.orbit G x := by
  intro x y
  refine ⟨sub _ _,?_⟩
  rintro ⟨g,rfl⟩
  by_contra no
  obtain ⟨L,h⟩ := test {x} (measurableSet_singleton x) g
  have low := h {x} (by
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨rfl,g,Finset.mem_singleton_self _,no⟩)
  have hi : ((L • ({x} : Finset X)).filter (· ∈ ({x} : Set X))) ⊆ ({x} : Finset X) :=
    fun z hz => Finset.mem_singleton.mpr (Finset.mem_filter.mp hz).2
  have bad := low.trans (Finset.card_le_card hi)
  simp at bad

end SparseErrors
