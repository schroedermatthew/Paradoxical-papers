import Paper8.GreedyApply
import Paper8.Translates
import Paper8.Labels

/-! The full-space cover and the first alternative of Proposition 2.
Finite quotient-label sets are chosen before translating the sources. -/

namespace Paper8

variable {G Q X : Type} [Group G] [Group Q] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]

def UniformCovers (π : G →* Q) (O : Set X) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → Set X) (E : Finset Q),
    (∀ j, IsCompact (P j)) ∧ (∀ x, ∃ j, x ∈ P j) ∧
    ∀ j (a : G), HasLabeledCover π E ((fun x => a • x) '' P j) O

omit [ContinuousConstSMul G X] in
theorem uniform_of_global {π : G →* Q} {O : Set X}
    (h : ∃ E : Finset Q, HasLabeledCover π E Set.univ O) : UniformCovers π O := by
  obtain ⟨E,hE⟩ := h
  refine ⟨Unit,inferInstance,fun _ => Set.univ,E,fun _ => isCompact_univ,
    fun x => ⟨(),Set.mem_univ x⟩,fun _ a => ?_⟩
  rwa [Set.image_univ_of_surjective (MulAction.surjective a)]

variable [Infinite Q] [Nonempty X]

omit [Nonempty X] in
theorem compare_uniform [Infinite X] (π : G →* Q) (hs : Function.Surjective π)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    (cover : ∀ O : Set X, IsOpen O → O.Nonempty → UniformCovers π O)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨p,hp,t⟩ := ht
  obtain ⟨O,v,ho,hn,inside,sep⟩ :=
    disjoint_translates ((minimal_iff_hits G X).mp hm) p hv hne
  obtain ⟨J,hJ,P,E,_,hc,hall⟩ := cover O ho hn
  exact proposition2a π hs hp t ha v inside sep E P hc hall

/-- Theorem A(a), locally finite kernel, with no bound on the sizes of
the finitely generated subgroups. -/
theorem theoremA_local [MeasurableSpace X] [BorelSpace X]
    (π : G →* Q) (hs : Function.Surjective π) (hk : LocalKernel π)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (hn : NoInvariantProbability G X) (ht : ∃ p, 0 < p ∧ Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let : Infinite X := hn.infinite
  exact compare_uniform π hs hm ha ht
    (fun _ ho he => uniform_of_global (local_cover π hs hk hm ho he)) hv hne

end Paper8
