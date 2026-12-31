import Paper10.OddCycles
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Paper 10: transitive graphs (Section 9)

In an infinite connected regular graph of degree `d` whose automorphism group is transitive on the vertices every nonempty finite set has
at least `d` edges to its complement. This is [CL17, Lemma 2.3]. The proof takes a finite set with as few outgoing edges as possible, and
among these sets a smallest one. By submodularity its images under automorphisms are equal to it or disjoint from it.
-/

namespace Paper10

open Set Function

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- The number of outgoing edges is submodular. -/
theorem edgesOut_submodular (hfin : ∀ x, (G.neighborSet x).Finite) {A B : Set V} (hA : A.Finite) (hB : B.Finite) :
    (edgesOut G (A ∩ B)).ncard + (edgesOut G (A ∪ B)).ncard ≤ (edgesOut G A).ncard + (edgesOut G B).ncard := by
  have f1 := finite_edgesOut hfin hA
  have f2 := finite_edgesOut hfin hB
  rw [← ncard_union_add_ncard_inter _ _ (finite_edgesOut hfin (hA.inter_of_left B)) (finite_edgesOut hfin (hA.union hB)),
    ← ncard_union_add_ncard_inter _ _ f1 f2]
  refine add_le_add (ncard_le_ncard ?_ (f1.union f2)) (ncard_le_ncard ?_ (f1.inter_of_left _))
  · rintro ⟨x, y⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · by_cases hy : y ∈ A
      · exact .inr ⟨h1.2, fun h => h2 ⟨hy, h⟩, h3⟩
      · exact .inl ⟨h1.1, hy, h3⟩
    · rcases h1 with h1 | h1
      · exact .inl ⟨h1, fun h => h2 (.inl h), h3⟩
      · exact .inr ⟨h1, fun h => h2 (.inr h), h3⟩
  · rintro ⟨x, y⟩ ⟨⟨h1, -, h3⟩, ⟨-, h2, -⟩⟩
    exact ⟨⟨h1.1, fun h => h2 (.inl h), h3⟩, ⟨h1.2, fun h => h2 (.inr h), h3⟩⟩

/-- Automorphisms preserve the number of outgoing edges. -/
theorem edgesOut_image (φ : G ≃g G) (K : Set V) : (edgesOut G (φ '' K)).ncard = (edgesOut G K).ncard := by
  have h : edgesOut G (φ '' K) = Prod.map φ φ '' edgesOut G K := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h2, h3⟩
      refine ⟨(u, φ.symm y), ⟨hu, fun h => h2 ⟨_, h, φ.apply_symm_apply y⟩, ?_⟩, by simp⟩
      rw [← φ.map_adj_iff, φ.apply_symm_apply]; exact h3
    · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, h4⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h4
      exact ⟨⟨u, h1, rfl⟩, fun ⟨w, hw, e⟩ => h2 (φ.injective e ▸ hw), φ.map_adj_iff.2 h3⟩
  rw [h, ncard_image_of_injective _ (φ.injective.prodMap φ.injective)]

/-- **[CL17, Lemma 2.3].** In an infinite connected regular graph of degree `d` with a transitive automorphism group every nonempty finite
set has at least `d` outgoing edges. -/
theorem le_edgesOut_of_transitive [Infinite V] (hconn : G.Connected) (hfin : ∀ x, (G.neighborSet x).Finite)
    (hreg : ∀ x, (G.neighborSet x).ncard = d) (htrans : ∀ u v, ∃ φ : G ≃g G, φ u = v) {K : Set V} (hK : K.Finite) (hne : K.Nonempty) :
    d ≤ (edgesOut G K).ncard := by
  classical
  -- a finite set with the least number of outgoing edges, and among these sets one with the least number of points
  have h1 : ∃ n, ∃ S : Set V, (S.Finite ∧ S.Nonempty) ∧ (edgesOut G S).ncard = n := ⟨_, K, ⟨hK, hne⟩, rfl⟩
  have hmin : ∀ S : Set V, S.Finite → S.Nonempty → Nat.find h1 ≤ (edgesOut G S).ncard := fun S hS hS' =>
    Nat.find_min' h1 ⟨S, ⟨hS, hS'⟩, rfl⟩
  have h2 : ∃ k, ∃ S : Set V, (S.Finite ∧ S.Nonempty) ∧ (edgesOut G S).ncard = Nat.find h1 ∧ S.ncard = k := by
    obtain ⟨S, hS, h⟩ := Nat.find_spec h1; exact ⟨_, S, hS, h, rfl⟩
  obtain ⟨S, ⟨hSf, hSne⟩, hSl, hSk⟩ := Nat.find_spec h2
  have hsmall : ∀ T : Set V, T.Finite → T.Nonempty → (edgesOut G T).ncard = Nat.find h1 → S.ncard ≤ T.ncard := fun T hT hT' h => by
    rw [hSk]; exact Nat.find_min' h2 ⟨T, ⟨hT, hT'⟩, h, rfl⟩
  refine le_trans ?_ (hmin K hK hne)
  -- an automorphism that maps a point of `S` into `S` maps `S` onto `S`
  have h3 : ∀ φ : G ≃g G, ∀ u ∈ S, φ u ∈ S → φ '' S = S := by
    intro φ u hu hφu
    have hT : (φ '' S).Finite := hSf.image φ
    have hI : (S ∩ φ '' S).Nonempty := ⟨φ u, hφu, u, hu, rfl⟩
    have h4 := edgesOut_submodular hfin hSf hT
    rw [edgesOut_image, hSl] at h4
    have h5 := hmin _ (hSf.inter_of_left (φ '' S)) hI
    have h6 := hmin _ (hSf.union hT) (hSne.mono subset_union_left)
    have h7 := hsmall _ (hSf.inter_of_left (φ '' S)) hI (by omega)
    have h8 : S ∩ φ '' S = S := eq_of_subset_of_ncard_le inter_subset_left h7 hSf
    have h9 : S ⊆ φ '' S := inter_eq_left.1 h8
    exact (eq_of_subset_of_ncard_le h9 (ncard_image_of_injective S φ.injective).le hT).symm
  -- so all points of `S` have the same number of outgoing edges
  obtain ⟨u, hu⟩ := hSne
  set e := (G.neighborSet u ∩ Sᶜ).ncard with he
  have h4 : ∀ v ∈ S, (G.neighborSet v ∩ Sᶜ).ncard = e := by
    intro v hv
    obtain ⟨φ, rfl⟩ := htrans u v
    have h5 := h3 φ u hu hv
    have h6 : G.neighborSet (φ u) ∩ Sᶜ = φ '' (G.neighborSet u ∩ Sᶜ) := by
      ext y
      constructor
      · rintro ⟨h7, h8⟩
        refine ⟨φ.symm y, ⟨?_, fun h => h8 (h5 ▸ ⟨_, h, φ.apply_symm_apply y⟩)⟩, φ.apply_symm_apply y⟩
        rw [SimpleGraph.mem_neighborSet, ← φ.map_adj_iff, φ.apply_symm_apply]; exact h7
      · rintro ⟨w, ⟨h7, h8⟩, rfl⟩
        refine ⟨φ.map_adj_iff.2 h7, fun h => h8 ?_⟩
        rw [← h5] at h
        obtain ⟨w', hw', h9⟩ := h
        exact φ.injective h9 ▸ hw'
    rw [h6, ncard_image_of_injective _ φ.injective]
  have h5 : S.ncard * e = Nat.find h1 := by
    rw [← hSl, ← sum_edgesOut hfin hSf, Finset.sum_congr rfl fun v hv => h4 v (hSf.mem_toFinset.1 hv), Finset.sum_const, smul_eq_mul,
      ← ncard_eq_toFinset_card S hSf]
  rw [← h5]
  -- some edge leaves `S`
  have h6 : 0 < e := by
    by_contra h0
    have h7 : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S := fun v hv w hvw => by
      by_contra hw
      have h8 := h4 v hv
      rw [Nat.eq_zero_of_not_pos h0, ncard_eq_zero ((hfin v).subset inter_subset_left)] at h8
      exact notMem_empty w (h8 ▸ ⟨hvw, hw⟩)
    have h8 : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b p
      induction p with
      | nil => exact id
      | cons a _ ih => exact fun h => ih (h7 _ h _ a)
    have h9 : S = univ := eq_univ_of_forall fun w => by
      obtain ⟨p⟩ := hconn.preconnected u w; exact h8 p hu
    exact infinite_univ (h9 ▸ hSf)
  -- `S` contains `u` and its neighbors in `S`
  have h7 : d + 1 ≤ S.ncard + e := by
    have h8 : insert u (G.neighborSet u) ⊆ S ∪ (G.neighborSet u ∩ Sᶜ) := by
      rintro y (rfl | hy)
      · exact .inl hu
      · by_cases h : y ∈ S
        · exact .inl h
        · exact .inr ⟨hy, h⟩
    have h9 := (ncard_le_ncard h8 (hSf.union ((hfin u).subset inter_subset_left))).trans (ncard_union_le _ _)
    rwa [ncard_insert_of_notMem (fun h => G.loopless.irrefl u h) (hfin u), hreg] at h9
  have h8 : e ≤ d := by
    rw [he, ← hreg u]; exact ncard_le_ncard inter_subset_left (hfin u)
  nlinarith [Nat.mul_le_mul_right e (show d + 1 - e ≤ S.ncard by omega), Nat.sub_add_cancel (show e ≤ d + 1 by omega)]

/-- The same for a graph whose components are infinite and have transitive automorphism groups. -/
theorem le_edgesOut_of_components (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = d)
    (h : ∀ c : G.ConnectedComponent, Infinite c ∧ ∀ u v : c, ∃ φ : c.toSimpleGraph ≃g c.toSimpleGraph, φ u = v) {K : Set V}
    (hK : K.Finite) (hne : K.Nonempty) : d ≤ (edgesOut G K).ncard := by
  obtain ⟨x, hx⟩ := hne
  let c := G.connectedComponentMk x
  obtain ⟨hinf, htrans⟩ := h c
  have hval : Injective (Subtype.val : c → V) := Subtype.val_injective
  have h1 : ∀ u : c, Subtype.val '' (c.toSimpleGraph.neighborSet u) = G.neighborSet u := by
    intro u
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hy
      have hyc : y ∈ c.supp := c.mem_supp_of_adj_mem_supp u.2 hy
      exact ⟨⟨y, hyc⟩, hy, rfl⟩
  have h2 := le_edgesOut_of_transitive (d := d) (K := Subtype.val ⁻¹' K) c.connected_toSimpleGraph
    (fun u => Finite.of_finite_image (h1 u ▸ hfin u) hval.injOn)
    (fun u => by rw [← ncard_image_of_injective _ hval, h1, hreg]) htrans (hK.preimage hval.injOn) ⟨⟨x, rfl⟩, hx⟩
  refine h2.trans ?_
  rw [← ncard_image_of_injective _ (hval.prodMap hval)]
  refine ncard_le_ncard ?_ (finite_edgesOut hfin hK)
  rintro _ ⟨⟨u, v⟩, ⟨h3, h4, h5⟩, rfl⟩
  exact ⟨h3, h4, h5⟩

open MeasureTheory in
/-- An expanding regular graph of positive degree whose components are infinite and have transitive automorphism groups has a Borel
matching that covers almost every vertex. -/
theorem transitive_matching [MeasurableSpace V] [StandardBorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv V V}
    (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 0 < d) (hreg : ∀ x, deg G x = d) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h1 : Expands μ G c₀)
    (h2 : ∀ c : G.ConnectedComponent, Infinite c ∧ ∀ u v : c, ∃ φ : c.toSimpleGraph ≃g c.toSimpleGraph, φ u = v) :
    ∃ m : V → V, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x :=
  regular_matching hG hfin hd hreg hc₀ h1 fun _ hK hodd =>
    le_edgesOut_of_components hfin hreg h2 hK ((ncard_pos hK).1 hodd.pos)

end Paper10
