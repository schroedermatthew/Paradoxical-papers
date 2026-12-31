import Paper2.FiniteAvoidance
import Paper2.EqualCells

/-! Value-preserving exchanges of disjoint floors, for §§5 and 10.2. -/

namespace Paper2.Towers
open Avoidance Graph.Named Cells

variable {X Q : Type*} [TopologicalSpace X] [AddCommMonoid Q] {μ : Set X → Q}
    {A B : Set X}

omit [AddCommMonoid Q] in
private theorem piece (f : X ≃ₜ X) (e : A ≃ₜ B)
    (hp : ∀ V, IsClopen V → value μ A V = value μ B (e '' V))
    (hl : ∀ x : A, f x.val = (e x).val) (hr : ∀ y : B, f.symm y.val = (e.symm y).val)
    (U : Set X) (hu : IsClopen U) : μ (f '' U ∩ B) = μ (U ∩ A) := by
  let V := (Subtype.val : A → X) ⁻¹' U
  have h₁ : Subtype.val '' V = U ∩ A := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
    · exact fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  have h₂ : Subtype.val '' (e '' V) = f '' U ∩ B := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z.val, hz, hl z⟩, (e z).property⟩
    · rw [Homeomorph.image_eq_preimage_symm]
      rintro ⟨hx, hb⟩
      have hy : e.symm ⟨x, hb⟩ ∈ V := by
        change (e.symm ⟨x, hb⟩).val ∈ U
        rw [← hr]
        exact hx
      exact ⟨⟨x, hb⟩, ⟨_, hy, e.apply_symm_apply _⟩, rfl⟩
  have he := hp V (hu.preimage continuous_subtypeVal)
  unfold value at he
  rw [h₁, h₂] at he
  exact he.symm

private theorem three_parts (h : ClopenValue μ) (ha : IsClopen A) (hb : IsClopen B)
    (hd : Disjoint A B) {U : Set X} (hu : IsClopen U) :
    μ U = μ (U ∩ A) + μ (U ∩ B) + μ (U \ (A ∪ B)) := by
  rw [← Pairing.partition h hu (ha.union hb), Set.inter_union_distrib_left]
  rw [h.union _ _ (hu.inter ha) (hu.inter hb)
    (hd.mono Set.inter_subset_right Set.inter_subset_right)]

/-- An exchange preserving every clopen value. Both halves use the same
homeomorphism in opposite directions, so the total swap is an involution. -/
theorem swap_exists_invol (h : ClopenValue μ) (hh : Homogeneous μ)
    (ha : IsClopen A) (hb : IsClopen B) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (he : μ A = μ B) :
    ∃ f : X ≃ₜ X, Function.Involutive f ∧ (∀ U, IsClopen U → μ (f '' U) = μ U) ∧
      (∀ x, x ∈ A → f x ∈ B) ∧ (∀ x, x ∈ B → f x ∈ A) ∧
      (∀ x, x ∉ A ∪ B → f x = x) := by
  obtain ⟨e, hp⟩ := hh A B ha hb hna hnb he
  let f := swapMap ha hb hd e
  have hl : ∀ x : A, f x.val = (e x).val := from_left e
  have hr : ∀ y : B, f y.val = (e.symm y).val := from_right hd e
  have off (x : X) (hx : x ∉ A ∪ B) : f x = x := by
    change exchange e x = x
    simp [exchange, show x ∉ A from fun h => hx (.inl h),
      show x ∉ B from fun h => hx (.inr h)]
  refine ⟨f, exchange_invol hd e, ?_, ?_, ?_, off⟩
  · intro U hu
    have hi : IsClopen (f '' U) := ⟨f.isClosedMap _ hu.1, f.isOpenMap _ hu.2⟩
    have hp' (V : Set B) (hv : IsClopen V) :
        value μ B V = value μ A (e.symm '' V) := by
      have hc : IsClopen (e.symm '' V) :=
        ⟨e.symm.isClosedMap _ hv.1, e.symm.isOpenMap _ hv.2⟩
      simpa [Set.image_image] using (hp _ hc).symm
    have out : f '' U \ (A ∪ B) = U \ (A ∪ B) := by
      rw [Homeomorph.image_eq_preimage_symm]
      ext x
      change (f x ∈ U ∧ x ∉ A ∪ B) ↔ (x ∈ U ∧ x ∉ A ∪ B)
      exact and_congr_left fun hx => by rw [off x hx]
    rw [three_parts h ha hb hd hi, three_parts h ha hb hd hu, out,
      piece f e hp hl hr U hu, piece f e.symm hp' hr hl U hu, add_comm (μ (U ∩ B))]
  · intro x hx
    rw [hl ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro x hx
    rw [hr ⟨x, hx⟩]
    exact (e.symm ⟨x, hx⟩).property

theorem swap_exists (h : ClopenValue μ) (hh : Homogeneous μ)
    (ha : IsClopen A) (hb : IsClopen B) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (he : μ A = μ B) :
    ∃ f : X ≃ₜ X, (∀ U, IsClopen U → μ (f '' U) = μ U) ∧
      (∀ x, x ∈ A → f x ∈ B) ∧ (∀ x, x ∈ B → f x ∈ A) ∧
      (∀ x, x ∉ A ∪ B → f x = x) := by
  obtain ⟨f, _, hf⟩ := swap_exists_invol h hh ha hb hna hnb hd he
  exact ⟨f, hf⟩

end Paper2.Towers

