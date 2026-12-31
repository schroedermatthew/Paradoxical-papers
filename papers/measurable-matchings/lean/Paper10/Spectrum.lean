import Paper10.FamilyCount
import Paper10.Regular
import Paper10.TestSets

/-!
# Paper 10: the bottom of the spectrum and small odd components (Section 9.1)

`lowest` is the number `m₀` of Proposition 11 and `highest` is the number `m₁` of the remark after it. The rest of the file contains the
counting facts for odd components with fewer than `d` outgoing edges and the choice of small unions of such components.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

section Spectrum

variable {X : Type*} [MeasurableSpace X]

/-- The quotients `⟨Δ f, f⟩ / ‖f‖²` for the nonzero functions `f` in `L²(X, μ)` with integral zero. -/
def quotients (μ : Measure X) (G : SimpleGraph X) : Set ℝ := {q | ∃ f : X → ℝ, MemLp f 2 μ ∧ ∫ x, f x ∂μ = 0 ∧ ∫ x, f x ^ 2 ∂μ ≠ 0 ∧
  q = (∫ x, lap G f x * f x ∂μ) / ∫ x, f x ^ 2 ∂μ}

/-- The infimum `m₀` of these quotients. -/
noncomputable def lowest (μ : Measure X) (G : SimpleGraph X) : ℝ := sInf (quotients μ G)

/-- The supremum `m₁` of these quotients. -/
noncomputable def highest (μ : Measure X) (G : SimpleGraph X) : ℝ := sSup (quotients μ G)

variable {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} [IsFiniteMeasure μ] {d : ℕ}

/-- All quotients lie between `0` and `2 d`. -/
theorem quotient_bounds (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {q : ℝ} (hq : q ∈ quotients μ G) : 0 ≤ q ∧ q ≤ 2 * d := by
  obtain ⟨f, hf, -, h1, rfl⟩ := hq
  have h2 : 0 < ∫ x, f x ^ 2 ∂μ := lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) h1.symm
  exact ⟨div_nonneg (lap_inner_nonneg hG hreg hf) h2.le, (div_le_iff₀ h2).2 (lap_inner_le hG hreg hf)⟩

theorem lowest_nonneg (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) : 0 ≤ lowest μ G :=
  Real.sInf_nonneg fun _ hq => (quotient_bounds hG hreg hq).1

theorem lowest_le (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {q : ℝ} (hq : q ∈ quotients μ G) : lowest μ G ≤ q :=
  csInf_le ⟨0, fun _ h => (quotient_bounds hG hreg h).1⟩ hq

theorem le_highest (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {q : ℝ} (hq : q ∈ quotients μ G) : q ≤ highest μ G :=
  le_csSup ⟨2 * d, fun _ h => (quotient_bounds hG hreg h).2⟩ hq

/-- The number `m₀` is the best constant of a spectral gap. -/
theorem spectralGap_lowest (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) : SpectralGap μ G (lowest μ G) := by
  intro f hf h0
  by_cases h1 : ∫ x, f x ^ 2 ∂μ = 0
  · rw [h1, mul_zero]; exact lap_inner_nonneg hG hreg hf
  · have h2 : 0 < ∫ x, f x ^ 2 ∂μ := lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm h1)
    exact (le_div_iff₀ h2).1 (lowest_le hG hreg ⟨f, hf, h0, h1, rfl⟩)

end Spectrum

section Counting

variable {X : Type*} {G : SimpleGraph X} {d : ℕ}

/-- Every edge inside `K` is counted twice in the sum of the degrees. -/
theorem parity_edgesOut (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) {K : Set X} (hK : K.Finite) :
    ∃ e, d * K.ncard = 2 * e + (edgesOut G K).ncard := by
  classical
  -- the ordered pairs of neighbors in `K`
  let F : Set (X × X) := {e | e.1 ∈ K ∧ e.2 ∈ K ∧ G.Adj e.1 e.2}
  have hF : F.Finite := (hK.prod hK).subset fun e he => ⟨he.1, he.2.1⟩
  obtain ⟨e, he⟩ := even_ncard_of_invol hF (m := Prod.swap) (fun e he => ⟨he.2.1, he.1, he.2.2.symm⟩)
    (fun e he h => he.2.2.ne (congrArg Prod.snd h)) Prod.swap_swap
  refine ⟨e, ?_⟩
  have h1 : F ∪ edgesOut G K = {e | e.1 ∈ K ∧ G.Adj e.1 e.2} := by
    ext ⟨x, y⟩
    simp only [F, edgesOut, mem_union, mem_ofPred_eq]
    tauto
  have h2 : Disjoint F (edgesOut G K) := Set.disjoint_left.2 fun e h h' => h'.2.1 h.2.1
  rw [← two_mul] at he
  rw [← he, ← ncard_union_eq h2 hF (finite_edgesOut hfin hK), h1]
  have h3 : {e : X × X | e.1 ∈ K ∧ G.Adj e.1 e.2} = ((hK.toFinset.sigma fun x => (hfin x).toFinset).image fun s => (s.1, s.2) : Finset (X × X)) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, Finset.coe_image, Finset.coe_sigma, mem_image, Finset.mem_coe, Finite.mem_toFinset,
      SimpleGraph.mem_neighborSet, Sigma.exists, Prod.mk.injEq, Set.mem_sigma_iff]
    exact ⟨fun h => ⟨x, y, h, rfl, rfl⟩, fun ⟨a, b, h, h4, h5⟩ => h4 ▸ h5 ▸ h⟩
  rw [h3, ncard_coe_finset, Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl), Finset.card_sigma,
    Finset.sum_congr rfl fun x _ => (ncard_eq_toFinset_card _ (hfin x)).symm.trans (hreg x), Finset.sum_const, smul_eq_mul,
    ← ncard_eq_toFinset_card K hK, mul_comm]

/-- **Odd sets with fewer than `d` outgoing edges** have more than `d` vertices. The number of outgoing edges has the same parity as `d`, so
it is at most `d - 2`. -/
theorem odd_of_few_edgesOut (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) {K : Set X} (hK : K.Finite)
    (hodd : Odd K.ncard) (h : (edgesOut G K).ncard < d) : d < K.ncard ∧ (edgesOut G K).ncard + 2 ≤ d := by
  classical
  constructor
  · by_contra! hs
    -- every vertex has at most `s - 1` neighbors in `K`
    have h1 : ∀ x ∈ hK.toFinset, d - K.ncard + 1 ≤ (G.neighborSet x ∩ Kᶜ).ncard := by
      intro x hx
      have hxK : x ∈ K := hK.mem_toFinset.1 hx
      have h2 : G.neighborSet x ⊆ (K \ {x}) ∪ (G.neighborSet x ∩ Kᶜ) := fun y hy => by
        by_cases hyK : y ∈ K
        · exact .inl ⟨hyK, fun h => G.loopless.irrefl x (by rw [mem_singleton_iff] at h; subst h; exact hy)⟩
        · exact .inr ⟨hy, hyK⟩
      have h3 := (ncard_le_ncard h2 (hK.sdiff.union ((hfin x).subset inter_subset_left))).trans (ncard_union_le _ _)
      rw [ncard_sdiff_singleton_of_mem hxK] at h3
      have h4 : (G.neighborSet x).ncard = d := hreg x
      have h5 := (ncard_pos hK).2 ⟨x, hxK⟩
      omega
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [sum_edgesOut hfin hK, ← ncard_eq_toFinset_card K hK, smul_eq_mul] at h2
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hs
    rw [show d - K.ncard + 1 = l + 1 by omega, hk] at h2
    rw [hk] at hl
    nlinarith
  · obtain ⟨e, he⟩ := parity_edgesOut hfin hreg hK
    obtain ⟨k, hk⟩ := hodd
    have h1 : Even (d * K.ncard) ↔ Even (2 * e + (edgesOut G K).ncard) := by rw [he]
    have h2 : ¬Even K.ncard := Nat.not_even_iff_odd.2 ⟨k, hk⟩
    rw [Nat.even_mul, Nat.even_add, or_iff_left h2, iff_true_left (even_two_mul e)] at h1
    rw [Nat.even_iff, Nat.even_iff] at h1
    omega

end Counting

end Paper10
