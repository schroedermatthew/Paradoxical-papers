import Paper5.ChargeDecode

/-! # Proposition 6 with topological amenability (§4.3) -/

namespace Paper5

open TopologicalSpace AmenableModel Euler

universe u
variable (Γ : Type u) [Group Γ] [Countable Γ]

/-- An exact group has a topologically amenable zero-dimensional model
carrying an integer charge. No nonamenability is needed for this part. -/
theorem exact_charge (h : ExactGroup Γ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : Nonempty X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Nonempty (Charge Γ X ℤ) ∧ TopologicallyAmenable Γ X := by
  obtain ⟨Y, _, _, _, _, _, _, hy⟩ := h
  obtain ⟨K, hn, hk, hc, hs, ha⟩ := exists_family hy
  let _ : Invariant K := ⟨hs⟩
  have hi := hn.image tests
  obtain ⟨x, hx⟩ := hi
  refine ⟨Codes (tests '' K), inferInstance, ⟨sample x hx⟩, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, amenable hk ha⟩
  exact ⟨charge ⟨x, hx⟩ (compact_tests hk) (convex_tests hc)⟩

/-- The additional conclusion of Proposition 6 for exact groups. -/
theorem proposition6_exact (hΓ : ¬Paper1.IsAmenable Γ) (h : ExactGroup Γ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : Nonempty X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Nonempty (Charge Γ X ℤ) ∧ ¬HasInvariantProbability Γ X ∧
        TopologicallyAmenable Γ X := by
  obtain ⟨X, _, _, _, _, _, _, _, ⟨ν⟩, ha⟩ := exact_charge Γ h
  obtain ⟨Y, _, _, _, _, _, _, _, ⟨μ⟩, hn⟩ := proposition6 Γ hΓ
  refine ⟨X × Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨ν.withIntegerFactor μ⟩, fun h' => ?_, ?_⟩
  · exact hn (h'.push ⟨Prod.snd, continuous_snd⟩ fun _ _ => rfl)
  · exact ha.lift ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl

variable {Γ} {R : Type*} [CommRing R]

theorem free_no_probability_exact [Infinite Γ] (hΓ : ¬Paper1.IsAmenable Γ) (h : ExactGroup Γ)
    (hu : OrdersInvertible Γ R) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X)
      (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
      (∀ (g : Γ) (x : X), g • x = x → g = 1) ∧
      Nonempty (Charge Γ X R) ∧ ¬HasInvariantProbability Γ X ∧ TopologicallyAmenable Γ X := by
  obtain ⟨X, _, _, _, _, hf, ⟨ν⟩⟩ := lemma4 hu
  obtain ⟨Y, _, _, _, _, _, _, _, ⟨μ⟩, hn, ha⟩ := proposition6_exact Γ hΓ h
  refine ⟨X × Y, inferInstance, cantor_times_compact, inferInstance, inferInstance,
    fun g x he => hf g x.1 (congrArg Prod.fst he), ⟨ν.withIntegerFactor μ⟩, fun h' => ?_, ?_⟩
  · exact hn (h'.push ⟨Prod.snd, continuous_snd⟩ fun _ _ => rfl)
  · exact ha.lift ⟨Prod.snd, continuous_snd⟩ fun _ _ => rfl

end Paper5
