import Paper7.MeetingPhysical

/-! # Paper 7, Lemma 5. One physical path, its complete input lists and their laws -/

open Function Set MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open Paper7.TreeGame.Fine.Geodesic
namespace Paper7.TreeGame

/-- Index 1 is the previous edge. Each input list is an equivalence with
the actual incoming colors. Its tails have the same law for every Borel
observation. The selected color and head are Borel functions of the tail. -/
theorem lemma5_full {n : ℕ} [NeZero n] {p : EdgeField n} {g t : X n → Palette n}
    {d : X n → ℕ} (R : Propagation p g t d) :
    ∃ (Y : Set (Label n)) (μ : Measure Y) (M : Meetings μ p g t),
      IsProbabilityMeasure μ ∧
      (∀ z, Injective (M.physicalPath z) ∧
        ∀ k, (M.physicalPath z k).val.length = k ∧
          (∀ b, read (go (M.enumerate k z b).val (M.physicalPath z (k+1))) =
            M.vertex k (M.move k b z)) ∧
          go (M.enumerate k z 1).val (M.physicalPath z (k+1)) = M.physicalPath z k) ∧
      (∀ k z, GoodEdge p g (t (M.vertex k z)) (M.vertex (k+1) z)) ∧
      (∀ k z b, (M.enumerate k z b).val = t (M.vertex k (M.move k b z)) ∧
        GoodEdge p g (M.enumerate k z b).val (M.vertex (k+1) z)) ∧
      (∀ (E : Type) [MeasurableSpace E] (k : ℕ) (b : Cyclic n) (observe : X n → E),
        Measurable observe → μ.map (observe ∘ M.vertex k ∘ M.move k b) =
          μ.map (observe ∘ M.vertex k)) ∧
      (∀ k z, 0 < M.amount k z → 0 < M.amount (k+1) z) ∧
      Tendsto (fun k => μ {z | 0 < M.amount k z}) atTop (𝓝 1) := by
  obtain ⟨Y,μ,M,prob,good,pers,lim⟩ := lemma5 R
  exact ⟨Y,μ,M,prob,M.physical_path R,good,
    fun k z b => ⟨M.enumerate_apply k z b,M.ready _ _ _ (M.enumerate k z b).property⟩,
    fun _ _ => M.law,pers,lim⟩

end Paper7.TreeGame
