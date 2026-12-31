import Paper10.CliqueMatching
import Paper10.FamilyEdges
import Paper10.ForestGrowth
import Paper10.Powers

/-!
# Paper 10: remarks between the numbered results

* `omega_le_of_matching` (Section 1.1): if a Borel matching covers almost every vertex, then `ω(A) ≤ μ(A)`.
* `forest_neighbors` (Section 1.3): in a `d`-regular forest a finite nonempty set `F` on one side has at least `(d - 1) |F| + 1` neighbors.
* `powerGraph_triangle` (Section 3): the graph of Proposition 3 contains triangles.
* `family_grows` (end of Section 4): the example after the proof of Lemma 5.
* `external_edges` (Section 10.4): a perfect matching of the graph with cliques uses one or three external edges at every clique.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

section Tutte

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {m : X → X}

/-- **Section 1.1.** If a Borel matching covers almost every vertex, then `ω(A) ≤ μ(A)`: almost every finite odd component of `G - A` has a
vertex whose partner lies in `A`. -/
theorem omega_le_of_matching (hG : R.IsGraph G) (hm : IsMatching G m) (hmm : Measurable m) (hcov : ∀ᵐ x ∂μ, m x ≠ x) {A : Set X}
    (hA : MeasurableSet A) : omega μ G A ≤ μ A := by
  -- the vertices whose partner lies in `A`, and the uncovered ones
  let T : Set X := m ⁻¹' A ∪ {x | m x = x}
  have hU : MeasurableSet {x | m x = x} := measurableSet_eq_fun hmm measurable_id
  have hT : MeasurableSet T := (hmm hA).union hU
  have h1 : ∀ K ∈ oddComps G A, (K ∩ T).Nonempty := by
    intro K hK
    by_contra h
    obtain ⟨x, hx, rfl, hfin, hodd⟩ := hK
    have h2 : ∀ y ∈ comp G A x, m y ≠ y ∧ m y ∉ A := fun y hy =>
      ⟨fun h3 => h ⟨y, hy, .inr h3⟩, fun h3 => h ⟨y, hy, .inl h3⟩⟩
    refine Nat.not_even_iff_odd.2 hodd (even_ncard_of_invol hfin (fun y hy => ?_) (fun y hy => (h2 y hy).1) hm.invol)
    exact (adj_comp hx hy (hm.adj y (h2 y hy).1)).resolve_left (h2 y hy).2
  have h2 : MeasurePreserving m μ μ := R.measurePreserving_of_invol hmm (fun x => by
    by_cases h : m x = x
    · rw [h]; exact R.refl x
    · exact hG.rel (hm.adj x h)) hm.invol
  calc omega μ G A ≤ μ (⋃₀ oddComps G A ∩ T) := (isFam_oddComps hG hA).count_le hT h1
    _ ≤ μ T := measure_mono inter_subset_right
    _ ≤ μ (m ⁻¹' A) + μ {x | m x = x} := measure_union_le _ _
    _ = μ A := by
      have h3 : μ {x | m x = x} = 0 := by simpa only [ae_iff, not_not] using hcov
      rw [h3, add_zero, h2.measure_preimage hA.nullMeasurableSet]

end Tutte

section Forest

variable {X : Type*} {G : SimpleGraph X} {d : ℕ}

/-- **Section 1.3.** Let `F` be a finite nonempty set of vertices in a `d`-regular forest, `d > 0`, without edges between its points. Then `F`
has at least `(d - 1) |F| + 1` neighbors. The `d |F|` edges at `F` belong to a finite forest whose vertices are the points of `F` and their
neighbors. -/
theorem forest_neighbors (hac : G.IsAcyclic) (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = d) (hd : 0 < d)
    {F : Set X} (hF : F.Finite) (hne : F.Nonempty) (hind : ∀ x ∈ F, ∀ y ∈ F, ¬G.Adj x y) :
    (d - 1) * F.ncard + 1 ≤ {y | ∃ x ∈ F, G.Adj x y}.ncard := by
  classical
  set N : Set X := {y | ∃ x ∈ F, G.Adj x y} with hN
  have hNfin : N.Finite := (hF.biUnion fun x _ => hfin x).subset fun y ⟨x, hx, e⟩ => mem_iUnion₂.2 ⟨x, hx, e⟩
  have hdisj : Disjoint F N := Set.disjoint_left.2 fun y hy ⟨x, hx, e⟩ => hind x hx y hy e
  have hW : (F ∪ N).Finite := hF.union hNfin
  have : Finite ↥(F ∪ N) := hW.to_subtype
  have : Nonempty ↥(F ∪ N) := (hne.mono subset_union_left).to_subtype
  -- the finite forest
  let K := G.induce (F ∪ N)
  have h1 : K.edgeSet.ncard + 1 ≤ F.ncard + N.ncard := by
    have h2 := (hac.induce (F ∪ N)).ncard_edgeSet_add_one_le_card
    rwa [Nat.card_coe_set_eq, ncard_union_eq hdisj hF hNfin] at h2
  -- the edges at the points of `F`
  let E : Finset (Σ _ : X, X) := hF.toFinset.sigma fun x => (hfin x).toFinset
  have h2 : E.card = d * F.ncard := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun x _ => (ncard_eq_toFinset_card _ (hfin x)).symm.trans (hreg x), Finset.sum_const, smul_eq_mul,
      ← ncard_eq_toFinset_card F hF, mul_comm]
  have hE : ∀ s ∈ E, s.1 ∈ F ∧ G.Adj s.1 s.2 := fun s hs => by
    simp only [E, Finset.mem_sigma, Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hs; exact hs
  have h3 : E.card ≤ K.edgeSet.ncard := by
    rw [← ncard_coe_finset]
    let f : (Σ _ : X, X) → Sym2 ↥(F ∪ N) := fun s =>
      if h : s.1 ∈ F ∧ G.Adj s.1 s.2 then s(⟨s.1, .inl h.1⟩, ⟨s.2, .inr ⟨s.1, h.1, h.2⟩⟩) else s(Classical.arbitrary _, Classical.arbitrary _)
    refine ncard_le_ncard_of_injOn f (fun s hs => ?_) (fun s hs s' hs' h => ?_) (toFinite _)
    · have h4 := hE s hs
      simp only [f, dite_eq_left h4]
      exact h4.2
    · have h4 := hE s hs
      have h5 := hE s' hs'
      simp only [f, dite_eq_left h4, dite_eq_left h5, Sym2.eq_iff] at h
      rcases h with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · obtain ⟨a, b⟩ := s; obtain ⟨a', b'⟩ := s'
        obtain rfl : a = a' := congrArg Subtype.val h6
        obtain rfl : b = b' := congrArg Subtype.val h7
        rfl
      · have h8 : s.2 = s'.1 := congrArg Subtype.val h7
        exact absurd (h8 ▸ h4.2) (hind _ h4.1 _ h5.1)
  rw [h2] at h3
  have h4 : d * F.ncard = (d - 1) * F.ncard + F.ncard := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
  omega

end Forest

/-- **Section 3.** For `r ≥ 2` the points `x`, `T x` and `T (T x)` form a triangle. -/
theorem powerGraph_triangle {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} (h : Aperiodic T) {r : ℕ} (hr : 2 ≤ r) (x : X) :
    (powerGraph T r).Adj x (T x) ∧ (powerGraph T r).Adj (T x) (T (T x)) ∧ (powerGraph T r).Adj x (T (T x)) := by
  refine ⟨(powerGraph_adj h).2 ⟨1, one_ne_zero, by rw [abs_one]; omega, power_one⟩,
    (powerGraph_adj h).2 ⟨1, one_ne_zero, by rw [abs_one]; omega, power_one⟩, (powerGraph_adj h).2 ⟨2, two_ne_zero, by rw [abs_two]; omega, ?_⟩⟩
  rw [show (2 : ℤ) = 1 + 1 by norm_num, power_add, power_one, power_one]

section Family

variable {V : Type*} {G : SimpleGraph V} {m : V → V} {K : Set V} {k : ℕ} {x y v w : V}

/-- **The example at the end of Section 4.** Let the family of the tail `y` at time `k` have `q` members, and suppose that an edge joins it to
another double vertex outside it. Then by time `k + q` either `y` has become double, or its family has grown. -/
theorem family_grows (hm : IsMatching G m) (hK : K.Finite) (hx : Free m K = {x}) (hy : y ∈ Tail G m K k) (hw : w ∈ Family G m K k y)
    (hv : v ∈ Dbl G m K k \ Family G m K k y) (e : G.Adj w v) :
    y ∈ Dbl G m K (k + (Family G m K k y).ncard) ∨ Family G m K k y ⊂ Family G m K (k + (Family G m K k y).ncard) y := by
  set q := (Family G m K k y).ncard with hq
  by_cases h : y ∈ Od G m K (k + q)
  · exact .inl ⟨ev_mono (Nat.le_add_right k q) hy.1, h⟩
  · right
    have h1 : Family G m K k y ⊆ Family G m K (k + q) y := family_mono (Nat.le_add_right k q)
    refine h1.ssubset_of_ne fun h2 => ?_
    have h3 := (lemma5 hm hK hx hy).2.2.2 (k + q) (Nat.le_add_right k q) ⟨ev_mono (Nat.le_add_right k q) hy.1, h⟩
    rw [← h2] at h3
    exact h3 (by omega) w hw v hv e

end Family

section Cliques

variable {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} {ℓ : X → X → Fin 4} {port : Fin 4 → Fin 5}

/-- **Section 10.4.** If a matching of the graph with cliques covers all points of the clique at `x`, then it uses one or three external edges
there, because the other points of the clique are matched with each other. -/
theorem external_edges {m : X × Fin 5 → X × Fin 5} (hm : IsMatching (replace G ℓ ⊤ port) m) (x : X) (hcov : ∀ u, m (x, u) ≠ (x, u)) :
    {u | (m (x, u)).1 ≠ x}.ncard = 1 ∨ {u | (m (x, u)).1 ≠ x}.ncard = 3 := by
  classical
  set S : Set (Fin 5) := {u | (m (x, u)).1 ≠ x} with hS
  -- the points that are matched inside the clique form pairs
  have h1 : Even Sᶜ.ncard := by
    have hin : ∀ u ∈ Sᶜ, m (x, u) = (x, (m (x, u)).2) := fun u hu => Prod.ext (not_not.1 hu) rfl
    let f : Fin 5 → Fin 5 := fun u => if u ∈ Sᶜ then (m (x, u)).2 else u
    have hf : ∀ u ∈ Sᶜ, f u = (m (x, u)).2 := fun u hu => ite_eq_left hu
    have h2 : ∀ u ∈ Sᶜ, f u ∈ Sᶜ ∧ f (f u) = u := fun u hu => by
      have h3 : m (x, f u) = (x, u) := by rw [hf u hu, ← hin u hu, hm.invol]
      have h4 : f u ∈ Sᶜ := not_not.2 (by rw [h3])
      exact ⟨h4, by rw [hf _ h4, h3]⟩
    refine even_ncard_of_invol (toFinite _) (fun u hu => (h2 u hu).1) (fun u hu h3 => hcov u ?_) fun u => ?_
    · rw [hin u hu, ← hf u hu, h3]
    · by_cases hu : u ∈ Sᶜ
      · exact (h2 u hu).2
      · have h3 : f u = u := ite_eq_right hu
        rw [h3, h3]
  have h2 : S.ncard + Sᶜ.ncard = 5 := by rw [ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- one point is not a port
  have h3 : S.ncard ≤ 4 := by
    have h4 : S ⊆ range port := fun u hu => by
      rcases hm.adj _ (hcov u) with h | h
      · exact absurd h.1.symm hu
      · exact ⟨_, h.2.1.symm⟩
    refine (ncard_le_ncard h4 (toFinite _)).trans ?_
    rw [← image_univ]
    refine (ncard_image_le (toFinite _)).trans ?_
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.even_iff] at h1
  omega

end Cliques

end Paper10
