import Paper6.FlowSelection

/-! # §9.3. From old short paths to one repaired insertion, uniformly -/

noncomputable section
namespace Paper6.Flow.Tentative
open Classical Finset Relation Paper5.Reduction

variable {Z V E : Type} [TopologicalSpace Z] [CompactSpace Z] [Countable E]
  (D : Tentative Z V E)

/-- For each insertion, start from an old flow f. The tentative values
are already correct at the new protected vertices. Both differences from
the old records are confined to T. The map chosen here need only be
continuous on the set of admissible inputs for an insertion at the root. -/
theorem one_insertion {m p : ℕ} (P : Z → Set V) (f : Z → E → ℤ)
    (same : ∀ z t, (D.G z).component = (D.G t).component)
    (small : ∀ z, (D.G z).small (P z) m)
    (esc : ∀ z, (D.G z).escapes) (one : ∀ z, (D.G z).oneEnd)
    (short : ∀ z, (D.G z).short D.C (P z) (f z) m p)
    (old : ∀ z, (D.G z).valid D.C (f z))
    (div : ∀ z x, (D.G z).divergence (f z) x = D.k)
    (inside : ∀ z, ∀ x ∈ D.P z, (D.G z).divergence (D.f z) x = D.k)
    (off : ∀ z e, (D.G z).src e ∉ D.T → D.f z e = f z e)
    (holes : ∀ z, ∀ x ∉ D.T, x ∈ P z ↔ x ∈ D.P z)
    (expand : ∀ z, (D.G z).expands D.C D.k (D.P z)) :
    ∃ u : Z → E → ℤ, Continuous u ∧ (∀ z, D.success z (u z)) ∧
      (∃ K : Finset V, ∀ z e, u z e ≠ f z e → (D.G z).src e ∈ K ∧ (D.G z).dst e ∈ K) ∧
      ∀ L : Finset (V × V), ∃ r, ∀ z, ∀ b ∈ L, b.1 ∉ D.P z →
        b.2 ∈ (D.G z).exterior (D.P z) b.1 →
        Reach ((D.G z).free D.C (D.P z) (u z)) r b.1 b.2 := by
  have point (z : Z) := (D.G z).after_insert D.C D.k (P z) (D.P z) (f z) (D.f z)
    (small z) (esc z) (one z) (short z) (old z) (D.valid z) (div z)
    (inside z) (off z) (holes z) (expand z)
  obtain ⟨u,hu,ok,T,ht⟩ := D.continuous_repair (fun z => (point z).1)
  refine ⟨u,hu,ok,?_,D.path_bound u hu ?_ same⟩
  · let K := D.T ∪ T.biUnion fun e => (D.src e).range_finite.toFinset
    have src (z : Z) (e : E) (he : u z e ≠ f z e) : (D.G z).src e ∈ K := by
      by_cases h : (D.G z).src e ∈ D.T
      · exact mem_union_left _ h
      have hm : e ∈ T := by
        by_contra hn
        exact he ((ht z e hn).trans (off _ _ h))
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨e,hm,(D.src e).range_finite.mem_toFinset.mpr (Set.mem_range_self z)⟩)
    refine ⟨K,fun z e he => ⟨src _ _ he,src z ((D.G z).rev e) ?_⟩⟩
    rwa [((ok z).1 e).2,(old z e).2,Ne,neg_inj]
  intro z
  exact (point z).2 _ (ok z).1 (ok z).2.1 (ok z).2.2

end Paper6.Flow.Tentative
