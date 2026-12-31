import Paper2.BoxEmbedding

/-! The subtraction in §10, the complement condition in §10.1 and
the numerical block loads of Figure 5. -/

namespace Paper2

/-- §10. Subtracting any clopen two-copy load from a clopen three-copy
load gives incident sum one. In a threshold-two forest the difference
must be negative on at least one edge. -/
theorem Forest.Threshold.subtraction {d n : ℕ} {F : Forest d n} (h : F.Threshold 2)
    {u v : F.V → Fin n → ℕ} (hu : F.G.Perfect u 2) (hv : F.G.Perfect v 3)
    (lu : IsLocallyConstant u) (lv : IsLocallyConstant v) :
    let w := fun x i => (v x i : ℤ) - u x i
    F.G.Signed w ∧ (∀ x, ∑ i, w x i = 1) ∧ ∃ x i, x ∈ F.G.active i ∧ w x i < 0 := by
  let w := fun x i => (v x i : ℤ) - u x i
  have hw : F.G.Signed w := by
    refine ⟨⟨?_, ?_⟩, lv.comp₂ lu (fun a b i => (a i : ℤ) - b i)⟩
    · intro x i hi
      simp [w, hu.off _ _ hi, hv.off _ _ hi]
    · intro x i hi
      simp [w, hu.symm _ _ hi, hv.symm _ _ hi]
  have sum (x) : ∑ i, w x i = 1 := by
    simp only [w, Finset.sum_sub_distrib, ← Nat.cast_sum, hv.total, hu.total]
    decide
  refine ⟨hw, sum, ?_⟩
  by_contra! hn
  have pos (x i) : 0 ≤ w x i := by
    by_cases hi : x ∈ F.G.active i
    · exact hn x i hi
    · rw [hw.off x i hi]
  have one : 1 ∈ (F.G.clopenSpectrum : Set ℕ) := by
    refine ⟨fun x i => (w x i).toNat, ⟨⟨?_, ?_⟩, ?_⟩, hw.lc.comp (fun z i => (z i).toNat)⟩
    · intro x i hi
      rw [hw.off x i hi]
      rfl
    · intro x i hi
      rw [hw.symm x i hi]
    · intro x
      apply Int.ofNat_inj.mp
      simp only [Nat.cast_sum, Int.toNat_of_nonneg (pos _ _), sum, Nat.cast_one]
  rw [h.clopen] at one
  exact (by decide : ¬ (1 = 0 ∨ 2 ≤ (1 : ℕ))) one

/-- §10.1. An ambient value-preserving automorphism taking one clopen
to another must also match their complements in value. -/
theorem complement_value {X Q : Type*} [TopologicalSpace X] {μ : Set X → Q}
    (f : X ≃ₜ X) (hf : ∀ D, IsClopen D → μ (f '' D) = μ D)
    {U V : Set X} (hu : IsClopen U) (he : f '' U = V) :
    μ Uᶜ = μ Vᶜ := by
  rw [← he, ← Homeomorph.image_compl, hf _ hu.compl]

/-- Figure 5. The first three pieces have deficit one, the fourth
has deficit three and the extra sheet has no deficit. -/
theorem figure_five :
    (∀ j : Fin 4, BlockData.deficit 2 3 (some j.val) = if j.val < 3 then 1 else 3) ∧
    BlockData.deficit 2 3 none = 0 ∧
    (∀ p, (∑ j ∈ Finset.range 3, blockDegree 2 j p) + BlockData.deficit 2 3 p = 3) :=
  ⟨by decide, rfl, BlockData.sum_deficit (by decide)⟩

end Paper2
