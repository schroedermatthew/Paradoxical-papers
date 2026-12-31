import Paper11.LemmaEighteen
import Paper11.Product
import Paper11.Requests

/-!
# Paper 11: refinements of a map (used in Section 10.3)

A map of an arm is prescribed on finitely many pairs of clopen sets. Inside these pairs we prescribe further disjoint pairs with equal values. Rule 2 of Section 4.1 gives a map with
all these prescriptions, since the remaining parts have equal values by subtraction.
-/

namespace Paper11

open Set Function

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
  {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ κ' : Charge X (F × Γ)} {U V : Set X}

/-- The value of the part of a piece outside the reserved sets. -/
theorem Charge.diff_reserved {G : Type*} [AddCommGroup G] (κ : Charge X G) {ι ι₂ : Type*} [Fintype ι₂] [DecidableEq ι] {P : ι → Set X} (hP : ∀ i, IsClopen (P i))
    (hPd : Pairwise (Disjoint on P)) (t : ι₂ → ι) {S : ι₂ → Set X} (hS : ∀ r, IsClopen (S r)) (hSd : Pairwise (Disjoint on S)) (hSP : ∀ r, S r ⊆ P (t r)) (i : ι) :
    κ (P i \ ⋃ r, S r) = κ (P i) - ∑ r, if t r = i then κ (S r) else 0 := by
  have h1 : P i ∩ ⋃ r, S r = ⋃ r ∈ Finset.univ.filter (fun r => t r = i), S r := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨hx, r, hr⟩
      refine ⟨r, by_contra fun hne => disjoint_left.1 (hPd hne) (hSP r hr) hx, hr⟩
    · rintro ⟨r, rfl, hr⟩
      exact ⟨hSP r hr, r, hr⟩
  have hc : IsClopen (⋃ r, S r) := isClopen_iUnion_of_finite hS
  rw [← κ.inter_add_diff (hP i) hc, h1, κ.biUnion _ _ (fun r _ => hS r) (fun r _ r' _ h => hSd h), Finset.sum_filter, add_sub_cancel_left]

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] in
/-- A map that carries the pieces of one partition into the pieces of another one matches them. -/
theorem IsSwap.preimage_piece {ι : Type*} {A B : ι → Set X} {σ : X → X} (h1 : IsSwap U V σ) (hAU : ⋃ i, A i = U) (hBV : ⋃ i, B i = V) (hBd : Pairwise (Disjoint on B))
    (h3 : ∀ i, ∀ x ∈ A i, σ x ∈ B i) (a : ι) : σ ⁻¹' A a = B a := by
  ext x
  constructor
  · intro hx
    have h5 := h3 a (σ x) hx
    rwa [h1.invol] at h5
  · intro hx
    have hxV : x ∈ V := by rw [← hBV]; exact mem_iUnion.2 ⟨a, hx⟩
    have h5 := h1.right x hxV
    rw [← hAU] at h5
    obtain ⟨b, hb⟩ := mem_iUnion.1 h5
    have h6 := h3 b (σ x) hb
    rw [h1.invol] at h6
    have h7 : b = a := by_contra fun hne => disjoint_left.1 (hBd hne) h6 hx
    exact h7 ▸ hb

/-- **A map with further prescribed pairs.** -/
theorem exists_refined_swap (hd : Disjoint U V) (hf : FillsOn κ U) (hf' : FillsOn κ' V) {ι ι₂ : Type*} [Finite ι] [Finite ι₂] {P R : ι → Set X}
    (hP : ∀ i, IsClopen (P i)) (hR : ∀ i, IsClopen (R i)) (hPd : Pairwise (Disjoint on P)) (hRd : Pairwise (Disjoint on R)) (hPU : ⋃ i, P i = U) (hRV : ⋃ i, R i = V)
    (e : ∀ i, κ (P i) = κ' (R i)) (t : ι₂ → ι) {S T : ι₂ → Set X} (hS : ∀ r, IsClopen (S r)) (hT : ∀ r, IsClopen (T r)) (hSd : Pairwise (Disjoint on S))
    (hTd : Pairwise (Disjoint on T)) (hSP : ∀ r, S r ⊆ P (t r)) (hTR : ∀ r, T r ⊆ R (t r)) (e' : ∀ r, κ (S r) = κ' (T r)) :
    ∃ σ, IsSwap U V σ ∧ Carries κ κ' U σ ∧ (∀ i, σ ⁻¹' P i = R i) ∧ ∀ r, σ ⁻¹' S r = T r := by
  classical
  have := Fintype.ofFinite ι₂
  let A : ι ⊕ ι₂ → Set X := Sum.elim (fun i => P i \ ⋃ r, S r) S
  let B : ι ⊕ ι₂ → Set X := Sum.elim (fun i => R i \ ⋃ r, T r) T
  have hSc : IsClopen (⋃ r, S r) := isClopen_iUnion_of_finite hS
  have hTc : IsClopen (⋃ r, T r) := isClopen_iUnion_of_finite hT
  have hd' : ∀ {P : ι → Set X} {S : ι₂ → Set X}, Pairwise (Disjoint on P) → Pairwise (Disjoint on S) → Pairwise (Disjoint on (Sum.elim (fun i => P i \ ⋃ r, S r) S : ι ⊕ ι₂ → Set X)) := by
    intro P S hPd hSd a b hab
    rcases a with i | r <;> rcases b with i' | r'
    · exact (hPd fun h => hab (congrArg Sum.inl h)).mono sdiff_subset sdiff_subset
    · exact disjoint_sdiff_left.mono_right (subset_iUnion S r')
    · exact disjoint_sdiff_right.mono_left (subset_iUnion S r)
    · exact hSd fun h => hab (congrArg Sum.inr h)
  have hu : ∀ {P : ι → Set X} {S : ι₂ → Set X} {U : Set X}, ⋃ i, P i = U → (∀ r, S r ⊆ P (t r)) → ⋃ a, (Sum.elim (fun i => P i \ ⋃ r, S r) S : ι ⊕ ι₂ → Set X) a = U := by
    intro P S U hPU hSP
    ext x
    rw [mem_iUnion, ← hPU, mem_iUnion]
    constructor
    · rintro ⟨i | r, hx⟩
      · exact ⟨i, hx.1⟩
      · exact ⟨t r, hSP r hx⟩
    · rintro ⟨i, hx⟩
      by_cases h : x ∈ ⋃ r, S r
      · obtain ⟨r, hr⟩ := mem_iUnion.1 h
        exact ⟨.inr r, hr⟩
      · exact ⟨.inl i, hx, h⟩
  have hA : ∀ a, IsClopen (A a) := fun a => by
    rcases a with i | r
    · exact (hP i).diff hSc
    · exact hS r
  have hB : ∀ a, IsClopen (B a) := fun a => by
    rcases a with i | r
    · exact (hR i).diff hTc
    · exact hT r
  have hAB : ∀ a, κ (A a) = κ' (B a) := fun a => by
    rcases a with i | r
    · change κ (P i \ ⋃ r, S r) = κ' (R i \ ⋃ r, T r)
      rw [κ.diff_reserved hP hPd t hS hSd hSP, κ'.diff_reserved hR hRd t hT hTd hTR, e]
      exact congrArg (κ' (R i) - ·) (Finset.sum_congr rfl fun r _ => by rw [e'])
    · exact e' r
  obtain ⟨σ, h1, h2, h3⟩ := exists_swap_pieces hd hf hf' hA hB (hd' hPd hSd) (hd' hRd hTd) (hu hPU hSP) (hu hRV hTR) hAB
  have h4 : ∀ a, σ ⁻¹' A a = B a := h1.preimage_piece (hu hPU hSP) (hu hRV hTR) (hd' hRd hTd) h3
  refine ⟨σ, h1, h2, fun i => ?_, fun r => h4 (.inr r)⟩
  have h5 : ∀ {P : ι → Set X} {S : ι₂ → Set X}, Pairwise (Disjoint on P) → (∀ r, S r ⊆ P (t r)) → P i = (P i \ ⋃ r, S r) ∪ ⋃ r : {r // t r = i}, S r.1 := by
    intro P S hPd hSP
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ ⋃ r, S r
      · obtain ⟨r, hr⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨⟨r, by_contra fun hne => disjoint_left.1 (hPd hne) (hSP r hr) hx⟩, hr⟩)
      · exact Or.inl ⟨hx, h⟩
    · rintro (hx | hx)
      · exact hx.1
      · obtain ⟨⟨r, hr⟩, hx⟩ := mem_iUnion.1 hx
        exact hr ▸ hSP r hx
  rw [h5 hPd hSP, h5 hRd hTR, preimage_union, preimage_iUnion]
  exact congrArg₂ (· ∪ ·) (h4 (.inl i)) (iUnion_congr fun r : {r // t r = i} => h4 (.inr r.1))

open Word in
/-- Finitely many clopen subsets of a product with the space of binary sequences are resolved by the words of one length. -/
theorem exists_level_prod {W : Type*} [TopologicalSpace W] [CompactSpace W] {ι : Type*} [Finite ι] {U : ι → Set (W × Cube)} (hU : ∀ i, IsClopen (U i)) :
    ∃ m, ∀ i x, Resolves m {ω | (x, ω) ∈ U i} := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ i, ∃ m, ∀ x, Resolves m {ω | (x, ω) ∈ U i} := fun i => by
    obtain ⟨k, P, Q, -, -, hQ, -, hP, hs, -⟩ := exists_rectangles (hU i)
    choose m hm using fun j => exists_resolves (hQ j)
    refine ⟨Finset.univ.sup m, fun x => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hP ▸ mem_univ x)
    rw [hs j x hj]
    exact (hm j).mono (Finset.le_sup (Finset.mem_univ j))
  choose m hm using h1
  exact ⟨Finset.univ.sup m, fun i x => (hm i x).mono (Finset.le_sup (Finset.mem_univ i))⟩

end Paper11
