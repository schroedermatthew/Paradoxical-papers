import Paper10.Regular
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Paper 10: regular graphs without odd cycles (Section 9)

In a regular graph of degree `d` without odd cycles every finite set with an odd number of vertices has at least `d` edges to its
complement (`le_edgesOut_of_no_odd_cycle`). So `regular_matching` applies to the expanding regular graphs without odd cycles.
-/

namespace Paper10

open Set Function

variable {X : Type*} {G : SimpleGraph X}

/-- A walk that is not a path contains a closed walk of positive length. -/
theorem exists_closed {a b : X} (q : G.Walk a b) (hq : ¬q.IsPath) :
    ∃ (u : X) (q₁ : G.Walk a u) (c : G.Walk u u) (q₂ : G.Walk u b), 0 < c.length ∧ q.length = q₁.length + c.length + q₂.length := by
  classical
  induction q with
  | nil => exact absurd SimpleGraph.Walk.IsPath.nil hq
  | @cons a v b e q ih =>
    by_cases h : q.IsPath
    · have h1 : a ∈ q.support := by
        by_contra h2; exact hq (h.cons h2)
      refine ⟨a, .nil, .cons e (q.takeUntil a h1), q.dropUntil a h1, by simp, ?_⟩
      have h2 := congrArg SimpleGraph.Walk.length (q.take_spec h1)
      rw [SimpleGraph.Walk.length_append] at h2
      simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]
      omega
    · obtain ⟨u, q₁, c, q₂, h1, h2⟩ := ih h
      exact ⟨u, .cons e q₁, c, q₂, h1, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- If every cycle has an even length, then so has every closed walk. -/
theorem even_closed (h : ∀ (v : X) (p : G.Walk v v), p.IsCycle → Even p.length) (v : X) (p : G.Walk v v) : Even p.length := by
  induction hn : p.length using Nat.strong_induction_on generalizing v p with
  | _ n ih =>
    subst hn
    cases p with
    | nil => exact Even.zero
    | @cons _ w _ e q =>
      by_cases hq : q.IsPath
      · by_cases he : s(v, w) ∈ q.edges
        · -- a path from `w` to `v` that uses this edge has length one
          have h1 : q.length = 1 := by
            cases q with
            | nil => exact absurd rfl e.ne
            | @cons _ u _ e' q' =>
              rw [SimpleGraph.Walk.cons_isPath_iff] at hq
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
              rcases he with he | he
              · have h2 : u = v := by
                  rcases Sym2.eq_iff.1 he with ⟨h3, _⟩ | ⟨h3, _⟩
                  · exact absurd h3 e.ne
                  · exact h3.symm
                subst h2
                rw [(SimpleGraph.Walk.isPath_iff_nil.1 hq.1).eq_nil]; rfl
              · exact absurd (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he) hq.2
          rw [SimpleGraph.Walk.length_cons, h1]; exact even_two
        · exact h v _ ((SimpleGraph.Walk.cons_isCycle_iff q e).2 ⟨hq, he⟩)
      · obtain ⟨u, q₁, c, q₂, h1, h2⟩ := exists_closed q hq
        have h3 := ih c.length (by rw [SimpleGraph.Walk.length_cons]; omega) u c rfl
        have h4 := ih _ (by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]; omega) v
          (.cons e (q₁.append q₂)) rfl
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append] at h4
        rw [SimpleGraph.Walk.length_cons, h2]
        rw [Nat.even_iff] at *
        omega

/-- **No odd cycles.** In a regular graph of degree `d` without odd cycles every finite set with an odd number of vertices has at least
`d` edges to its complement. -/
theorem le_edgesOut_of_no_odd_cycle {d : ℕ} (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = d)
    (h : ∀ (v : X) (p : G.Walk v v), p.IsCycle → Even p.length) {K : Set X} (hK : K.Finite) (hodd : Odd K.ncard) :
    d ≤ (edgesOut G K).ncard := by
  classical
  obtain ⟨c⟩ := SimpleGraph.isBipartite_iff_forall_walk_even_length.2 (even_closed h)
  -- the two sides
  let P : Fin 2 → Finset X := fun i => hK.toFinset.filter fun x => c x = i
  have hP : (P 0).card + (P 1).card = K.ncard := by
    rw [ncard_eq_toFinset_card K hK, ← Finset.card_filter_add_card_filter_not (s := hK.toFinset) (fun x => c x = 0)]
    congr 2
    ext x; simp only [P, Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  -- counting the edges at the larger side
  have key : ∀ i j : Fin 2, i ≠ j → d * (P i).card ≤ d * (P j).card + (edgesOut G K).ncard := by
    intro i j hij
    have h1 : ∀ x ∈ P i, d ≤ ((P j).filter fun y => G.Adj x y).card + (G.neighborSet x ∩ Kᶜ).ncard := by
      intro x hx
      have h2 : G.neighborSet x ⊆ (((P j).filter fun y => G.Adj x y : Finset X) : Set X) ∪ (G.neighborSet x ∩ Kᶜ) := by
        intro y hy
        by_cases hyK : y ∈ K
        · left
          simp only [P, Finset.coe_filter, Finset.mem_filter, mem_ofPred_eq]
          refine ⟨⟨hK.mem_toFinset.2 hyK, ?_⟩, hy⟩
          have h3 := c.valid hy
          have h4 := (Finset.mem_filter.1 hx).2
          omega
        · exact .inr ⟨hy, hyK⟩
      rw [← hreg x]
      refine (ncard_le_ncard h2 ((Finset.finite_toSet _).union ((hfin x).subset inter_subset_left))).trans ((ncard_union_le _ _).trans ?_)
      rw [ncard_coe_finset]
    have h2 : ∑ x ∈ P i, ((P j).filter fun y => G.Adj x y).card ≤ d * (P j).card := by
      have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P i) (t := P j) G.Adj
      rw [show ∑ x ∈ P i, ((P j).filter fun y => G.Adj x y).card = ∑ x ∈ P i, (Finset.bipartiteAbove G.Adj (P j) x).card from rfl, h3,
        mul_comm]
      refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
      rw [← hreg y, ← ncard_coe_finset]
      refine ncard_le_ncard (fun x hx => ?_) (hfin y)
      exact ((Finset.mem_bipartiteBelow G.Adj).1 hx).2.symm
    have h3 : ∑ x ∈ P i, (G.neighborSet x ∩ Kᶜ).ncard ≤ (edgesOut G K).ncard := by
      rw [← sum_edgesOut hfin hK]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc d * (P i).card = ∑ _x ∈ P i, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ P i, (((P j).filter fun y => G.Adj x y).card + (G.neighborSet x ∩ Kᶜ).ncard) := Finset.sum_le_sum h1
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h2 h3
  -- the numbers of vertices of the two sides are different
  rw [← hP, Nat.odd_iff] at hodd
  rcases lt_trichotomy (P 0).card (P 1).card with h1 | h1 | h1
  · have h2 := key 1 0 (by decide)
    have h3 : d * ((P 0).card + 1) ≤ d * (P 1).card := Nat.mul_le_mul_left d h1
    rw [mul_add, mul_one] at h3
    omega
  · omega
  · have h2 := key 0 1 (by decide)
    have h3 : d * ((P 1).card + 1) ≤ d * (P 0).card := Nat.mul_le_mul_left d h1
    rw [mul_add, mul_one] at h3
    omega

open MeasureTheory in
/-- An expanding regular graph of positive degree without odd cycles has a Borel matching that covers almost every vertex. -/
theorem bipartite_matching [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X}
    (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) {d : ℕ} (hd : 0 < d) (hreg : ∀ x, deg G x = d) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h1 : Expands μ G c₀) (hcyc : ∀ (v : X) (p : G.Walk v v), p.IsCycle → Even p.length) :
    ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x :=
  regular_matching hG hfin hd hreg hc₀ h1 fun _ hK hodd => le_edgesOut_of_no_odd_cycle hfin hreg hcyc hK hodd

end Paper10
