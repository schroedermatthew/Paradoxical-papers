import Paper7.FreeMinimal

/-! # Paper 7, §7.5. The passage from the free subspace to the compact action -/

open Function Set TopologicalSpace Topology
namespace Paper7.Extension
variable {G Y Z : Type} [Group G] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z]

/-- Clopen piecewise bijections pull back without a freeness assumption
and without requiring a surjection. -/
theorem pull_clopen {i j : ℕ} (p : Y → Z) (hp : Continuous p)
    (he : ∀ (g : G) x, p (g • x) = g • p x)
    (h : ClopenEquiv G Z i j) : ClopenEquiv G Y i j := by
  obtain ⟨l,hf,hl,hi,hs⟩ := h
  refine ⟨l ∘ tagMap p,hf.subset (range_comp_subset_range _ _),
    hl.comp_continuous ((hp.comp continuous_fst).prodMk continuous_snd),
    injective_over p he l hi,?_⟩
  rw [← range_eq_univ,range_over p he,hs.range_eq,preimage_univ]

variable [Countable G] [Infinite G] [Nonempty Y] [T1Space Y] [SecondCountableTopology Y]
    [ZeroDimensionalSpace Y] [ContinuousConstSMul G Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Z] [MetrizableSpace Z] [ZeroDimensionalSpace Z] [ContinuousConstSMul G Z]
    [MulAction.IsMinimal G Z]

/-- What remains as input here is the recurrent action and the exclusion
on its free subspace. Both the separating colors and the compact free
minimal Cantor action are constructed. -/
theorem compact_extension {n : ℕ} (j : Y → Z) (emb : IsEmbedding j)
    (eqv : ∀ (g : G) y, j (g • y) = g • j y)
    (free : ∀ g : G, g ≠ 1 → ∀ y : Y, g • y ≠ y)
    (upper : ClopenEquiv G Z (n+1) n)
    (lower : ∀ k, 1 ≤ k → k < n → ¬ Packs G Y (k+1) k) :
    ∃ A : Data G Y Z, A.j = j ∧
      letI : MeasurableSpace A.K := borel _
      Nonempty A.K ∧ CompactSpace A.K ∧ MetrizableSpace A.K ∧ ZeroDimensionalSpace A.K ∧
      PerfectSpace A.K ∧ ContinuousConstSMul G A.K ∧ MulAction.IsMinimal G A.K ∧
      (∀ g : G, g ≠ 1 → ∀ x : A.K, g • x ≠ x) ∧ Surjective A.proj ∧
      ClopenEquiv G A.K (n+1) n ∧ ∀ k, 1 ≤ k → k < n → ¬ Packs G A.K (k+1) k := by
  obtain ⟨A,ha⟩ := make j emb eqv free
  let : MulAction.IsMinimal G A.K := A.minimal
  let : MeasurableSpace A.K := borel _
  let : BorelSpace A.K := ⟨rfl⟩
  refine ⟨A,ha,inferInstance,inferInstance,inferInstance,inferInstance,
    Data.perfect_of_minimal A.free,inferInstance,A.minimal,A.free,?_,
    pull_clopen A.proj A.continuous_proj A.proj_smul upper,?_⟩
  · intro z
    let x := Classical.arbitrary A.K
    change z ∈ range A.proj
    exact closure_minimal (show MulAction.orbit G (A.proj x) ⊆ range A.proj from by
      rintro _ ⟨g,rfl⟩
      exact ⟨g • x,rfl⟩) (isCompact_range A.continuous_proj).isClosed
        (MulAction.dense_orbit G (A.proj x) z)
  · intro k hk hk' h
    exact lower k hk hk' (pullback A.lift A.lift_smul A.continuous_lift.measurable h)

end Paper7.Extension
