import Paper9.AbsorbSample

/-! §6.1. Closed thin sets occupy an arbitrarily small fraction of
every sufficiently late tower class. The limit measure argument
does not use a representation by a Bratteli diagram. -/

open Set Filter Topology MeasureTheory
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {R : X → X → Prop} {C : Set X}

lemma room (A : Exhaustion R) (hr : Equivalence R) (hc : IsClosed C) (ht : Thin R C)
    {N : ℕ} (p : 0 < N) (n : ℕ) :
    ∃ k > n, ∀ x, (fiber (A.T k) x ∩ C).ncard * N ≤ (fiber (A.T k) x).ncard := by
  by_contra! no
  let k (i : ℕ) := n + i + 1
  choose x bad using fun i => no (k i) (by unfold k; omega)
  let μ (i) := sample (A.tower (k i)) (x i)
  have ne : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  have lb (i) : (1 : ENNReal) / N ≤ (μ i : Measure X) C := by
    let B := fiber (A.T (k i)) (x i)
    have b : (B.ncard : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (positive (A.tower _) _).ne'
    unfold μ
    rw [sample_apply,ENNReal.div_le_iff ne (ENNReal.natCast_ne_top _),
      ENNReal.div_eq_inv_mul,mul_assoc]
    have e : (B.ncard : ENNReal) ≤ ((B ∩ C).ncard : ENNReal) * N := by
      exact_mod_cast (bad i).le
    exact (ENNReal.inv_mul_cancel b (ENNReal.natCast_ne_top _)).symm.le.trans
      (mul_le_mul_right e _)
  obtain ⟨ν,u,hu,lim⟩ := CompactSpace.tendsto_subseq μ
  have hi : Invariant R (ν : Measure X) := by
    refine limit_invariant A hr (m := k ∘ u) ?_ (x ∘ u) lim
    exact tendsto_atTop_mono (fun i => by change u i ≤ n + u i + 1; omega) hu.tendsto_atTop
  have bound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim hc
  rw [ht ν inferInstance hi] at bound
  have e : (1 : ENNReal) / N ≤ 0 :=
    (le_limsup_of_frequently_le (Frequently.of_forall fun i => lb (u i))).trans bound
  exact (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top N)).not_ge e

end Paper9.Absorb
