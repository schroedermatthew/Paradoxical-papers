import Paper11.Charge
import Mathlib.Topology.ClopenBox

/-!
# Paper 11: products of charges (Section 4)

For a clopen subset `U` of `X × Y` with `Y` compact the section `{y | (x, y) ∈ U}` is a locally constant function of `x`. The product of two
charges is the integral of the charge of the sections. It is the only charge with the value `β (κ A) (ν B)` on every clopen rectangle `A × B`.
-/

namespace Paper11

open Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The section of a clopen set is a locally constant function of the first coordinate. -/
theorem locallyConstant_section [CompactSpace Y] {U : Set (X × Y)} (hU : IsClopen U) : IsLocallyConstant fun x => {y | (x, y) ∈ U} := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h1 : ∀ W : Set (X × Y), IsOpen W → {y | (x, y) ∈ U} ×ˢ {x} ⊆ Prod.swap ⁻¹' W →
      ∀ᶠ x' in nhds x, ∀ y, (x, y) ∈ U → (x', y) ∈ W := fun W hW h => by
    have h2 : IsCompact {y | (x, y) ∈ U} := (hU.1.preimage (Continuous.prodMk_right x)).isCompact
    obtain ⟨u, v, -, hv, hu', hv', h3⟩ := generalized_tube_lemma h2 isCompact_singleton (hW.preimage continuous_swap) h
    filter_upwards [hv.mem_nhds (singleton_subset_iff.1 hv')] with x' hx' y hy
    exact h3 (mk_mem_prod (hu' hy) hx')
  have h3 : ∀ W : Set (X × Y), IsOpen W → {y | (x, y) ∉ U} ×ˢ {x} ⊆ Prod.swap ⁻¹' W →
      ∀ᶠ x' in nhds x, ∀ y, (x, y) ∉ U → (x', y) ∈ W := fun W hW h => by
    have h2 : IsCompact {y | (x, y) ∉ U} := (hU.compl.1.preimage (Continuous.prodMk_right x)).isCompact
    obtain ⟨u, v, -, hv, hu', hv', h3⟩ := generalized_tube_lemma h2 isCompact_singleton (hW.preimage continuous_swap) h
    filter_upwards [hv.mem_nhds (singleton_subset_iff.1 hv')] with x' hx' y hy
    exact h3 (mk_mem_prod (hu' hy) hx')
  filter_upwards [h1 U hU.2 (by rintro ⟨y, x'⟩ ⟨h, rfl⟩; exact h), h3 Uᶜ hU.1.isOpen_compl (by rintro ⟨y, x'⟩ ⟨h, rfl⟩; exact h)] with x' h4 h5
  ext y
  exact ⟨fun h => by_contra fun h' => h5 y h' h, h4 y⟩

theorem isClopen_section {U : Set (X × Y)} (hU : IsClopen U) (x : X) : IsClopen {y | (x, y) ∈ U} := hU.preimage (Continuous.prodMk_right x)

/-- A clopen set in a product of compact spaces is a finite disjoint union of clopen rectangles whose first sides are disjoint. -/
theorem exists_rectangles [CompactSpace X] [CompactSpace Y] {U : Set (X × Y)} (hU : IsClopen U) :
    ∃ (n : ℕ) (P : Fin n → Set X) (Q : Fin n → Set Y), (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧ (∀ i, IsClopen (Q i)) ∧
      Pairwise (Disjoint on P) ∧ ⋃ i, P i = univ ∧ (∀ i, ∀ x ∈ P i, {y | (x, y) ∈ U} = Q i) ∧ U = ⋃ i, P i ×ˢ Q i := by
  obtain ⟨n, P, Q, h1, h2, h3, h4, h5, -⟩ := (locallyConstant_section hU).exists_levels
  refine ⟨n, P, Q, h1, h2, fun i => ?_, h3, h4, h5, ?_⟩
  · obtain ⟨x, hx⟩ := h2 i
    rw [← h5 i x hx]
    exact isClopen_section hU x
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 (h4 ▸ mem_univ x : x ∈ ⋃ i, P i)
      exact ⟨i, hi, by rw [← h5 i x hi]; exact h⟩
    · rintro ⟨i, hi, h⟩
      rw [← h5 i x hi] at h
      exact h

namespace Charge

/-- The product of two charges whose values are paired by `β`. -/
noncomputable def prod [CompactSpace X] [CompactSpace Y] (β : A →+ B →+ C) (κ : Charge X A) (ν : Charge Y B) : Charge (X × Y) C where
  toFun U := κ.int β fun x => ν {y | (x, y) ∈ U}
  union' U V hU hV h := by
    have h1 : (fun x => ν {y | (x, y) ∈ U ∪ V}) = (fun x => ν {y | (x, y) ∈ U}) + fun x => ν {y | (x, y) ∈ V} := funext fun x =>
      ν.union (isClopen_section hU x) (isClopen_section hV x) (disjoint_left.2 fun y hy hy' => disjoint_left.1 h hy hy')
    rw [h1]
    exact κ.int_add β ((locallyConstant_section hU).comp ν) ((locallyConstant_section hV).comp ν)

variable [CompactSpace X] [CompactSpace Y] (β : A →+ B →+ C) (κ : Charge X A) (ν : Charge Y B)

theorem prod_apply (U : Set (X × Y)) : κ.prod β ν U = κ.int β fun x => ν {y | (x, y) ∈ U} := rfl

theorem prod_rect {P : Set X} (hP : IsClopen P) (Q : Set Y) : κ.prod β ν (P ×ˢ Q) = β (κ P) (ν Q) := by
  classical
  rw [prod_apply, ← κ.int_indicator β hP]
  refine congrArg _ (funext fun x => ?_)
  by_cases h : x ∈ P
  · rw [ite_eq_left h]; exact congrArg ν (ext fun y => ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩)
  · rw [ite_eq_right h, ← ν.empty]; exact congrArg ν (ext fun y => ⟨fun h' => absurd h'.1 h, fun h' => h'.elim⟩)

/-- Two charges on a product that agree on the clopen rectangles agree on all clopen sets. -/
theorem ext_rect {μ μ' : Charge (X × Y) C} (h : ∀ P Q, IsClopen P → IsClopen Q → μ (P ×ˢ Q) = μ' (P ×ˢ Q)) {U : Set (X × Y)} (hU : IsClopen U) :
    μ U = μ' U := by
  obtain ⟨n, P, Q, h1, -, h2, h3, -, -, rfl⟩ := exists_rectangles hU
  have h4 : Pairwise (Disjoint on fun i => P i ×ˢ Q i) := fun i j hij => (h3 hij).set_prod_left _ _
  rw [μ.iUnion _ (fun i => (h1 i).prod (h2 i)) h4, μ'.iUnion _ (fun i => (h1 i).prod (h2 i)) h4]
  exact Finset.sum_congr rfl fun i _ => h _ _ (h1 i) (h2 i)

/-- Products of maps that carry charges to charges carry the product charges. -/
theorem prod_preimage {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] [CompactSpace X'] [CompactSpace Y'] {κ : Charge X A}
    {κ' : Charge X' A} {ν : Charge Y B} {ν' : Charge Y' B} {f : X → X'} {g : Y → Y'} (hf : Continuous f) (hg : Continuous g)
    (hκ : ∀ P, IsClopen P → κ (f ⁻¹' P) = κ' P) (hν : ∀ Q, IsClopen Q → ν (g ⁻¹' Q) = ν' Q) {U : Set (X' × Y')} (hU : IsClopen U) :
    κ.prod β ν (Prod.map f g ⁻¹' U) = κ'.prod β ν' U := by
  refine ext_rect (μ := (κ.prod β ν).push (hf.prodMap hg)) (fun P Q hP hQ => ?_) hU
  have h1 : Prod.map f g ⁻¹' (P ×ˢ Q) = (f ⁻¹' P) ×ˢ (g ⁻¹' Q) := rfl
  rw [push_apply, h1, prod_rect _ _ _ (hP.preimage hf), prod_rect _ _ _ hP, hκ P hP, hν Q hQ]

theorem prod_univ : κ.prod β ν univ = β (κ univ) (ν univ) := by rw [← univ_prod_univ, prod_rect _ _ _ isClopen_univ]

end Charge

end Paper11
