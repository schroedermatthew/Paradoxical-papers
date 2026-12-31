import Paper5.ReductionModels

namespace Paper5.Reduction
open Paper1
variable {G : Type} [Group G] [Countable G]

omit [Countable G] in
theorem infinite (h : ¬IsAmenable G) : Infinite G := by
  classical
  by_contra! hf
  let _ := Fintype.ofFinite G
  obtain ⟨_,_,_,he⟩ := exists_symmetric_expansion h 2
  have a := (he Finset.univ).trans (Finset.card_le_univ _)
  rw [Finset.card_univ] at a
  have b := Fintype.card_pos (α := G)
  omega

/-- The reduction of Theorem D to Section 13 and Proposition 15.
The two inputs concern only the base action and a free factor. -/
theorem theoremD_of_bases (h : ¬IsAmenable G)
    (h13 : ∀ (φ : FreeGroup Bool →* G), Function.Injective φ →
      ∀ k : ℕ, 2 ≤ k → BasePair G k)
    (h15 : ∀ (H : Subgroup G) (S : Finset H), Expands S → ¬IsAmenable H → OneEnd H →
      ∀ k : ℕ, 2 ≤ k → BasePair G k) (k : ℕ) :
    Model G k ∧ (0 < k → Subshift G k) := by
  have : Infinite G := infinite h
  by_cases hz : k = 0
  · subst k
    exact ⟨infinite_model G,fun hk => (Nat.lt_irrefl _ hk).elim⟩
  have b : BasePair G k := by
    by_cases hk : k = 1
    · exact hk.symm ▸ base_one h
    rcases dichotomy h with ⟨φ,hφ⟩|⟨H,S,e,nh,o⟩
    · exact h13 φ hφ k (by omega)
    · exact h15 H S e nh o k (by omega)
  exact ⟨b.model,fun _ => b.subshift⟩

end Paper5.Reduction
