import Paper2.Separation
import Paper2.Portion

noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] {G : Graph V I}

structure Signed (G : Graph V I) (w : V → I → ℤ) : Prop extends G.Valid w where
  lc : IsLocallyConstant w

theorem Signed.add {w u : V → I → ℤ} (h : G.Signed w) (g : G.Signed u) :
    G.Signed (w + u) := by
  refine ⟨⟨?_,?_⟩,h.lc.add g.lc⟩
  · intro x i hx
    simp [h.off _ _ hx,g.off _ _ hx]
  · intro x i hx
    simp [h.symm _ _ hx,g.symm _ _ hx]

theorem Signed.neg {w : V → I → ℤ} (h : G.Signed w) : G.Signed (-w) := by
  refine ⟨⟨?_,?_⟩,h.lc.comp Neg.neg⟩
  · intro x i hx
    simp [h.off _ _ hx]
  · intro x i hx
    simp [h.symm _ _ hx]

variable [Fintype I]

theorem single_piece {r : Set V × Set V} (hr : r ∈ G.pairs) (c : ℤ) :
    ∃ w, G.Signed w ∧ ∀ x, (∑ i, w x i) =
      if x ∈ G.left then c * (r.1.indicator (fun _ => (1:ℤ)) x - r.2.indicator (fun _ => 1) x)
      else -(c * (r.1.indicator (fun _ => (1:ℤ)) x - r.2.indicator (fun _ => 1) x)) := by
  have hc := (G.pairs_clopen _ hr).2
  obtain ⟨j,hu,hs,he⟩ := hr
  have ht (x : V) (h : x ∈ r.2) : x ∈ G.active j ∧ x ∉ G.left := by
    rw [he] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨G.stays _ _ (hs hy).1,fun h' => (G.changes _ _ (hs hy).1).mp h' (hs hy).2⟩
  let U := r.1 ∪ r.2
  have hflip (x : V) : G.turn j x ∈ U ↔ x ∈ U := by
    simp only [U,he,Set.mem_union,(G.turn j).injective.mem_set_image]
    have h : x ∈ G.turn j '' r.1 ↔ G.turn j x ∈ r.1 := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        rwa [G.invol]
      · exact fun h => ⟨_,h,G.invol _ _⟩
    rw [h,or_comm]
  let e := fun i => if i = j then c else 0
  refine ⟨fun x => @ite _ (x ∈ U) (propDecidable _) e 0,⟨⟨?_,?_⟩,
    lc_if (hu.union hc) (.const e) (.const 0)⟩,?_⟩
  · intro x i h
    split
    next hx =>
      have hj : x ∈ G.active j := hx.elim (fun a => (hs a).1) (fun a => (ht _ a).1)
      exact ite_eq_right (by rintro rfl; contradiction)
    · rfl
  · intro x i _
    by_cases hij : i = j
    · subst i
      by_cases hx : x ∈ U <;> simp [hflip,hx]
    · split <;> split <;> simp [e,hij]
  · intro x
    by_cases hx : x ∈ G.left
    · have h : x ∉ r.2 := fun h => (ht x h).2 hx
      by_cases hy : x ∈ r.1 <;> simp [U,e,hx,hy,h]
    · have h : x ∉ r.1 := fun h => hx (hs h).2
      by_cases hy : x ∈ r.2 <;> simp [U,e,hx,hy,h]

variable [CompactSpace V]

theorem polar (h : ¬ HasInvariantProb G.pairs) :
    ∃ w, G.Signed w ∧ (∀ x ∈ G.left, 1 ≤ ∑ i, w x i) ∧
      (∀ x ∉ G.left, (∑ i, w x i) ≤ -1) := by
  obtain ⟨n,p,c,hp,hc⟩ := exists_separator G.pairs_clopen h
  choose w hw he using fun j => single_piece (hp j) (c j)
  have hs (s : Finset (Fin n)) : G.Signed (∑ j ∈ s, w j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,.const 0⟩
    | @insert a s h ih =>
      rw [Finset.sum_insert h]
      exact (hw a).add ih
  refine ⟨_,hs Finset.univ,?_,?_⟩
  · intro x hx
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [he,ite_eq_left hx]
    exact hc x
  · intro x hx
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [he,ite_eq_right hx, Finset.sum_neg_distrib]
    exact neg_le_neg (hc x)

theorem Signed.bound {w : V → I → ℤ} (hw : G.Signed w) :
    ∃ A : ℕ, ∀ x i, (-(A : ℤ) ≤ w x i ∧ w x i ≤ A) := by
  have hf : (Set.range fun z : V × I => (w z.1 z.2).natAbs).Finite :=
    ((hw.lc.range_finite.prod (Set.finite_univ (α := I))).image
      (fun z => (z.1 z.2).natAbs)).subset (by
        rintro _ ⟨⟨x,i⟩,rfl⟩
        exact ⟨(w x,i),⟨Set.mem_range_self x,Set.mem_univ i⟩,rfl⟩)
  obtain ⟨A,hA⟩ := hf.bddAbove
  refine ⟨A,fun x i => ?_⟩
  have h : (w x i).natAbs ≤ A := hA (Set.mem_range_self (x,i))
  omega

end Paper2.Graph
