import Paper10.Completion
import Paper10.LemmaNine

/-!
# Paper 10: Lemma 9 for sets measurable in the completion (Section 8)

Remove a common invariant null set from both sides. They become Borel, and a set of remaining
vertices has the same neighbors as before. A Borel matching of the remaining graph is already
a matching of the original graph, with all removed points fixed.
-/

namespace Paper10

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : SimpleGraph X} {P Q : Set X}

/-- Simultaneous Borel representatives of the two sides with unchanged neighborhoods. -/
private theorem borel_sides [MeasurableEq X] {R : MPRel μ} (hH : R.IsGraph H) (hs : TwoSided H P Q)
    (hP : NullMeasurableSet P μ) (hQ : NullMeasurableSet Q μ) :
    ∃ Z, μ Z = 0 ∧ R.IsGraph (del H Z) ∧ TwoSided (del H Z) (P \ Z) (Q \ Z) ∧
      MeasurableSet (P \ Z) ∧ MeasurableSet (Q \ Z) ∧ ∀ J ⊆ P \ Z, nbrs (del H Z) J = nbrs H J := by
  obtain ⟨P', Z₁, hP', hZ₁, hZ₁0, hZ₁s, h₁⟩ := R.exists_borel hP
  obtain ⟨Q', Z₂, hQ', hZ₂, hZ₂0, hZ₂s, h₂⟩ := R.exists_borel hQ
  let Z := Z₁ ∪ Z₂
  have hZ : MeasurableSet Z := hZ₁.union hZ₂
  have hZs : ∀ x y, R.r x y → x ∈ Z → y ∈ Z :=
    fun x y hxy hx => hx.imp (hZ₁s x y hxy) (hZ₂s x y hxy)
  refine ⟨Z, measure_union_null hZ₁0 hZ₂0, hH.del hZ, ?_, ?_, ?_, ?_⟩
  · intro x y e
    rcases hs x y e.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨⟨hx, e.2.1⟩, hy, e.2.2⟩
    · exact .inr ⟨⟨hx, e.2.1⟩, hy, e.2.2⟩
  · have he : P \ Z = P' \ Z := Set.ext fun x => and_congr_left fun hx => h₁ x fun h => hx (.inl h)
    rw [he]
    exact hP'.diff hZ
  · have he : Q \ Z = Q' \ Z := Set.ext fun x => and_congr_left fun hx => h₂ x fun h => hx (.inr h)
    rw [he]
    exact hQ'.diff hZ
  · intro J hJ
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, e.1⟩
    · rintro ⟨x, hx, e⟩
      have hxZ := (hJ hx).2
      exact ⟨x, hx, e, hxZ, fun hy => hxZ (hZs y x (hH.rel e.symm) hy)⟩

variable [StandardBorelSpace X] [IsFiniteMeasure μ] {h : ℕ → PartialEquiv X X}

/-- **Lemma 9(a)** for measurable sides and all measurable test sets in the completion of μ. -/
theorem lemma9_a_completed (hH : IsGivenBy H μ h) (hfin : ∀ x, (H.neighborSet x).Finite)
    (hs : TwoSided H P Q) (hPQ : Disjoint P Q) (hP : NullMeasurableSet P μ) (hQ : NullMeasurableSet Q μ)
    (hJ : ∀ J ⊆ P, NullMeasurableSet J μ → μ.real J ≤ μ.real (nbrs H J)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : X → X, IsMatching H m ∧ Measurable m ∧ μ.real ({x | m x = x} ∩ P) ≤ ε := by
  obtain ⟨Z, hZ0, hH', hs', hP', -, hN⟩ := borel_sides (hH.isGraph hfin) hs hP hQ
  obtain ⟨m, hm, hmm, hmiss⟩ := lemma9_a_on hH' hs' (hPQ.mono sdiff_subset sdiff_subset) hP'
    (fun J hj hjm => by
      rw [hN J hj]
      exact hJ J (hj.trans sdiff_subset) hjm.nullMeasurableSet) hε
  refine ⟨m, ⟨hm.invol, fun x hx => (hm.adj x hx).1⟩, hmm, le_trans (measureReal_congr ?_).le hmiss⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
  exact ⟨fun h => ⟨h.1, h.2, hx⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- **Lemma 9(b)** with (22) tested on all measurable subsets of the measurable left side. -/
theorem lemma9_b_completed (hH : IsGivenBy H μ h) (hfin : ∀ x, (H.neighborSet x).Finite)
    (hs : TwoSided H P Q) (hPQ : Disjoint P Q) (hP : NullMeasurableSet P μ) (hQ : NullMeasurableSet Q μ)
    {a η : ℝ} (ha : 0 < a) (hPa : μ.real P = a) (hQa : μ.real Q = a) (hη : 0 < η)
    (hJ : ∀ J ⊆ P, NullMeasurableSet J μ → μ.real J + η * (μ.real J * (a - μ.real J)) ≤ μ.real (nbrs H J)) :
    ∃ m : X → X, IsMatching H m ∧ Measurable m ∧ ∀ᵐ x ∂μ, x ∈ P ∪ Q → m x ≠ x := by
  obtain ⟨Z, hZ0, hH', hs', hP', hQ', hN⟩ := borel_sides (hH.isGraph hfin) hs hP hQ
  have hZ : μ.real Z = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).2 hZ0
  obtain ⟨m, hm, hmm, hcov⟩ := lemma9_b_on hH' hs' (hPQ.mono sdiff_subset sdiff_subset) hP' hQ' ha
    ((measureReal_sdiff_null hZ).trans hPa) ((measureReal_sdiff_null hZ).trans hQa) hη (fun J hj hjm => by
      rw [hN J hj]
      exact hJ J (hj.trans sdiff_subset) hjm.nullMeasurableSet)
  refine ⟨m, ⟨hm.invol, fun x hx => (hm.adj x hx).1⟩, hmm, ?_⟩
  filter_upwards [hcov, measure_eq_zero_iff_ae_notMem.1 hZ0] with x hmx hx
  exact fun h => hmx (h.imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩))

end Paper10
