import Paper10.FormulaTwentyFive
import Paper10.Glue

/-!
# Paper 10: matchings that miss little, and the final matching (proof of Proposition 10)

`exists_matching_miss` gives the matchings `M_i` and formula (26). `exists_perfect_of_limit` is the last paragraph of the proof.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} {G : SimpleGraph X} {A : Set X} {L : ℕ} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [StandardBorelSpace X]
  {φ : X → ℝ} {η a : ℝ} [IsProbabilityMeasure μ]

theorem critComps_subset : critComps G L A ⊆ oddComps G A := fun _ h => h.1.1

/-- **Formula (26).** There is a matching of `G` that misses at most a set of the measure `ρ + (μ(A) - |𝒦|_μ + ε) + ε`. -/
theorem exists_matching_miss (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hη : 0 ≤ η) (hgap : TutteGap μ G η)
    (hA : MeasurableSet A) (L : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M : X → X, IsMatching G M ∧ Measurable M ∧
      μ.real {x | M x = x} ≤ rest μ G L A + (μ.real A - (count μ (critComps G L A)).toReal + ε) + ε := by
  have hC := isFam_critComps (L := L) hG hφ hφm hA
  obtain ⟨P, hPs, hP, hP1⟩ := hC.exists_transversal hφ hφm
  have hH := isGraph_pairGraph hG hC hA hP hP1
  have hPA := disjoint_of_subset (critComps_subset (L := L)) hPs
  have hcount := hC.count_eq_measure hP hPs hP1
  -- Lemma 9(a)
  obtain ⟨m, hm, hmm, hmiss⟩ := lemma9_a_on hH twoSided_pairGraph hPA hP (fun J hJ hJm => by
    have h1 := gap_of_meeting hG hA hC critComps_subset hPs hP hP1 hη hgap hJ hJm
    have h2 : 0 ≤ η * (μ.real J * (μ.real P - μ.real J)) :=
      mul_nonneg hη (mul_nonneg measureReal_nonneg (sub_nonneg.2 (measureReal_mono hJ)))
    linarith) hε
  obtain ⟨M, hM, hMm, hMA, hMK⟩ := exists_assembled hG hφ hφm hA hC critComps_subset (fun K hK => hK.2) hPs hP hP1 hm hmm
  refine ⟨M, hM, hMm, ?_⟩
  have h1 : {x | M x = x} ⊆ (A ∪ ⋃₀ critComps G L A)ᶜ ∪ {x | m x = x} ∩ A ∪ {x | m x = x} ∩ P := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact .inl (.inr ⟨by_contra fun h => hMA x hxA h hx, hxA⟩)
    · by_cases hxK : x ∈ ⋃₀ critComps G L A
      · obtain ⟨h2, h3⟩ := hMK x hxK hx; exact .inr ⟨h3, h2⟩
      · exact .inl (.inl fun h => h.elim hxA hxK)
  have h2 := uncovered_add hH twoSided_pairGraph hPA hP hA hm hmm
  have h3 := (measureReal_mono (μ := μ) h1).trans ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [hcount]
  change _ ≤ rest μ G L A + (μ.real A - μ.real P + ε) + ε
  rw [rest]
  linarith

/-- **The matching.** If `|𝒦|_μ = μ(A)` and almost every point outside `A` lies in a member of `𝒦`, then `G` has a matching that covers
almost every vertex. -/
theorem exists_perfect_of_limit (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hη : 0 < η) (hgap : TutteGap μ G η)
    (hA : MeasurableSet A) (ha : 0 < a) (hAa : μ.real A = a) (hCa : (count μ (critComps G L A)).toReal = a) (hrest : rest μ G L A = 0) :
    ∃ M : X → X, IsMatching G M ∧ Measurable M ∧ ∀ᵐ x ∂μ, M x ≠ x := by
  have hC := isFam_critComps (L := L) hG hφ hφm hA
  obtain ⟨P, hPs, hP, hP1⟩ := hC.exists_transversal hφ hφm
  have hH := isGraph_pairGraph hG hC hA hP hP1
  have hPA := disjoint_of_subset (critComps_subset (L := L)) hPs
  have hPa : μ.real P = a := by rw [← hCa, hC.count_eq_measure hP hPs hP1]; rfl
  -- Lemma 9(b)
  obtain ⟨m, hm, hmm, hcov⟩ := lemma9_b_on hH twoSided_pairGraph hPA hP hA ha hPa hAa hη fun J hJ hJm => by
    have h1 := gap_of_meeting hG hA hC critComps_subset hPs hP hP1 hη.le hgap hJ hJm
    rwa [hPa] at h1
  obtain ⟨M, hM, hMm, hMA, hMK⟩ := exists_assembled hG hφ hφm hA hC critComps_subset (fun K hK => hK.2) hPs hP hP1 hm hmm
  refine ⟨M, hM, hMm, ?_⟩
  have h2 : ∀ᵐ x ∂μ, x ∉ (A ∪ ⋃₀ critComps G L A)ᶜ :=
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (by finiteness)).1 hrest)
  filter_upwards [hcov, h2] with x hx hx2 hx3
  rw [mem_compl_iff, not_not] at hx2
  rcases hx2 with h | h
  · exact hMA x h (hx (.inr h)) hx3
  · obtain ⟨h4, h5⟩ := hMK x h hx3; exact hx (.inl h4) h5

end Paper10
