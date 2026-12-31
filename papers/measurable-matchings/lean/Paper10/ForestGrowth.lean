import Paper10.Balls
import Paper10.FamilySum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Paper 10: finite sets in four-regular forests (Section 10.4)

A finite nonempty set `M` of vertices of a forest contains at most `|M| - 1` edges. So in a four-regular forest at least `2 |M| + 2` edges
leave `M`, and the balls grow exponentially.
-/

namespace Paper10

open Set Function

variable {X : Type*} {G : SimpleGraph X} {d n : ℕ} {x : X}

/-- **Edges that leave a finite set in a forest.** The set `M` contains at most `|M| - 1` edges, and each of them is counted twice in the sum
of the degrees. -/
theorem forest_edgesOut (hac : G.IsAcyclic) (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = d) {M : Set X}
    (hM : M.Finite) (hne : M.Nonempty) : d * M.ncard + 2 ≤ 2 * M.ncard + (edgesOut G M).ncard := by
  classical
  have : Fintype M := hM.fintype
  have : Nonempty M := hne.to_subtype
  let K := G.induce M
  have h1 : K.edgeSet.ncard + 1 ≤ M.ncard := by
    have := (hac.induce M).ncard_edgeSet_add_one_le_card
    rwa [Nat.card_coe_set_eq] at this
  -- the ordered pairs of neighbors in `M`
  let F : Set (X × X) := {e | e.1 ∈ M ∧ e.2 ∈ M ∧ G.Adj e.1 e.2}
  have hF : F.Finite := (hM.prod hM).subset fun e he => ⟨he.1, he.2.1⟩
  have h2 : F.ncard = 2 * K.edgeSet.ncard := by
    have h3 : F = Prod.map Subtype.val Subtype.val '' ((Finset.univ.filter fun e : M × M => K.Adj e.1 e.2 : Finset (M × M)) : Set (M × M)) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨ha, hb, e⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩), rfl⟩
      · rintro ⟨⟨⟨a', ha⟩, ⟨b', hb⟩⟩, h, h4⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        exact ⟨ha, hb, (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩
    rw [h3, ncard_image_of_injective _ (Subtype.val_injective.prodMap Subtype.val_injective), ncard_coe_finset, ← SimpleGraph.coe_edgeFinset,
      ncard_coe_finset]
    exact (SimpleGraph.two_mul_card_edgeFinset (G := K)).symm
  -- the sum of the degrees
  have h3 : d * M.ncard = F.ncard + (edgesOut G M).ncard := by
    have h4 : F ∪ edgesOut G M = ((hM.toFinset.sigma fun x => (hfin x).toFinset).image fun s => (s.1, s.2) : Finset (X × X)) := by
      ext ⟨a, b⟩
      simp only [F, edgesOut, mem_union, mem_ofPred_eq, Finset.coe_image, Finset.coe_sigma, mem_image, Finset.mem_coe, Finite.mem_toFinset,
        SimpleGraph.mem_neighborSet, Sigma.exists, Prod.mk.injEq, Set.mem_sigma_iff]
      constructor
      · rintro (⟨h5, _, h6⟩ | ⟨h5, _, h6⟩) <;> exact ⟨a, b, ⟨h5, h6⟩, rfl, rfl⟩
      · rintro ⟨a', b', ⟨h5, h6⟩, rfl, rfl⟩
        by_cases hb : b' ∈ M
        · exact .inl ⟨h5, hb, h6⟩
        · exact .inr ⟨h5, hb, h6⟩
    have h5 : Disjoint F (edgesOut G M) := Set.disjoint_left.2 fun e h h' => h'.2.1 h.2.1
    rw [← ncard_union_eq h5 hF (finite_edgesOut hfin hM), h4, ncard_coe_finset, Finset.card_image_of_injective _ (by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl), Finset.card_sigma,
      Finset.sum_congr rfl fun x _ => (ncard_eq_toFinset_card _ (hfin x)).symm.trans (hreg x), Finset.sum_const, smul_eq_mul,
      ← ncard_eq_toFinset_card M hM, mul_comm]
  omega

/-- The points in the ball of radius `n + 1` that are not in the ball of radius `n` receive all edges that leave the smaller ball. -/
theorem edgesOut_ball_le (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = d) :
    (edgesOut G (ball G n x)).ncard ≤ d * (ball G (n + 1) x \ ball G n x).ncard := by
  classical
  have hB : (ball G (n + 1) x \ ball G n x).Finite := (finite_ball hfin).sdiff
  have h1 : Prod.swap '' edgesOut G (ball G n x) ⊆
      ((hB.toFinset.sigma fun x => (hfin x).toFinset).image fun s => (s.1, s.2) : Finset (X × X)) := by
    rintro _ ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, rfl⟩
    simp only [Finset.coe_image, Finset.coe_sigma, mem_image, Set.mem_sigma_iff, Finset.mem_coe, Finite.mem_toFinset,
      SimpleGraph.mem_neighborSet, Sigma.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨b, a, ⟨⟨.inr ⟨a, h1, h3⟩, h2⟩, h3.symm⟩, rfl, rfl⟩
  rw [← ncard_image_of_injective _ Prod.swap_injective]
  refine (ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_sigma, Finset.sum_congr rfl fun x _ => (ncard_eq_toFinset_card _ (hfin x)).symm.trans (hreg x), Finset.sum_const, smul_eq_mul,
    ← ncard_eq_toFinset_card _ hB, mul_comm]

/-- **Exponential growth.** In a four-regular forest the balls grow at least by the factor `3 / 2`. -/
theorem ball_growth (hac : G.IsAcyclic) (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = 4) (n : ℕ) (x : X) :
    3 ^ n ≤ 2 ^ n * (ball G n x).ncard := by
  induction n with
  | zero => rw [show ball G 0 x = {x} from rfl, ncard_singleton]; norm_num
  | succ n ih =>
    have h1 := forest_edgesOut hac hfin hreg (finite_ball hfin) ⟨x, mem_ball_self (G := G) (n := n)⟩
    have h2 := edgesOut_ball_le (n := n) (x := x) hfin hreg
    have h3 := ncard_sdiff_add_ncard_of_subset (ball_mono (G := G) (x := x) (Nat.le_succ n)) (finite_ball hfin)
    have h4 : 3 * (ball G n x).ncard ≤ 2 * (ball G (n + 1) x).ncard := by
      rw [show n.succ = n + 1 from rfl] at h3; omega
    calc 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      _ ≤ 3 * (2 ^ n * (ball G n x).ncard) := Nat.mul_le_mul_left 3 ih
      _ = 2 ^ n * (3 * (ball G n x).ncard) := by ring
      _ ≤ 2 ^ n * (2 * (ball G (n + 1) x).ncard) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ (n + 1) * (ball G (n + 1) x).ncard := by ring

end Paper10
