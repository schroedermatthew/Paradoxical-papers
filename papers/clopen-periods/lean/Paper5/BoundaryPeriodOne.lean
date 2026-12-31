import Paper5.Threshold
import Paper5.ChargeFree
import Paper1.Corollary93
import Paper1.Tarski

/-!
# Paper 5, Theorem D at period one for arbitrary countable nonamenable groups

Code a paradoxical decomposition of the group (Paper 1, Corollary 8.2)
in a shift on a finite alphabet. Paper 1's clopen equations for the
two partitions pass to the orbit closure. The equation for one pulls
back through every equivariant continuous map, including both inclusions
of minimal closed subsystems and projections of products.
-/

namespace Paper5.PeriodOne

open Paper1 TopologicalSpace

variable {Γ : Type} [Group Γ] {X : Type} [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X]

/-- Pass from Paper 1's tagged partitions to the stack equality. -/
theorem doubling {I : Type} [Fintype I] {s : I → Γ} {t : I → Fin 2} {P : I → Set X}
    (hc : ∀ i, IsClopen (P i)) (hp : IsCopies s t P) : Equidecomp Γ X 1 2 := by
  classical
  apply equidecomp_iff.mpr
  refine ⟨I, inferInstance, P, s, hc, ?_, ?_⟩
  · intro x
    rw [← stack_univ]
    exact count_split P x _ (fun _ _ => Set.mem_univ _) fun _ => hp.source x
  · intro y
    let Q := fun (j : Fin 2) (i : I) => {z | t i = j ∧ z ∈ motion (s i) '' P i}
    have pair (j : Fin 2) : ∑ i, stack (Q j i) 1 y = 1 := by
      have e := count_split (Q j) y Set.univ (fun _ _ => Set.mem_univ _) (fun _ => hp.target j y)
      simpa [stack] using e
    have eq (i : I) : stack (motion (s i) '' P i) 1 y = ∑ j, stack (Q j i) 1 y := by
      rw [Finset.sum_eq_single (t i)]
      · simp [Q, stack]
      · intro j _ hj
        simp [Q, stack, Ne.symm hj]
      · simp
    simp_rw [eq]
    rw [Finset.sum_comm]
    simp_rw [pair]
    simp [height]

theorem period_one_of_map {Y : Type} [TopologicalSpace Y] [MulAction Γ Y]
    [ContinuousConstSMul Γ Y] (p : C(X,Y)) (he : ∀ g : Γ, ∀ x, p (g • x) = g • p x)
    (hp : period Γ Y = 1) : period Γ X = 1 :=
  Nat.eq_one_of_dvd_one (hp ▸ period_dvd_of_map p he)

/-- The full shift has alphabet `I → Bool`. A coordinate records membership
of one of the finitely many pieces at each group element. -/
theorem compact_shift [Countable Γ] (hg : ¬IsAmenable Γ) :
    ∃ (I : Type) (_ : Fintype I) (K : SubMulAction Γ (Shift Γ I)),
      IsClosed (K : Set (Shift Γ I)) ∧ Nonempty K ∧ period Γ K = 1 := by
  classical
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let _ : ContinuousConstSMul Γ Γ := ⟨fun _ => continuous_of_discreteTopology⟩
  obtain ⟨S, _, _, hs⟩ := corollary82_nonamenable.{0,0} hg (le_refl 2)
  obtain ⟨P, hp, _⟩ := hs Γ fun _ _ h => mul_eq_right.mp h
  let I := S × Fin 2
  let B := fun i : I => P i.1 i.2
  let s := fun i : I => (i.1 : Γ)
  let t := fun i : I => i.2
  have hB : IsCopies s t B := isDecomposition_iff_isCopies.mp hp
  let f : Γ → Shift Γ I := fun x g i => decide (g⁻¹ * x ∈ B i)
  have hf (g x : Γ) : f (g • x) = g • f x := by
    funext h i
    rw [Shift.smul_apply]
    simp [f, mul_assoc]
  let K : SubMulAction Γ (Shift Γ I) := {
    carrier := closure (Set.range f)
    smul_mem' := fun g x hx => map_mem_closure (continuous_const_smul g) hx (by
      rintro _ ⟨v,rfl⟩
      exact ⟨_, hf g v⟩) }
  let p : Γ → K := fun g => ⟨f g, subset_closure (Set.mem_range_self g)⟩
  have hd : DenseRange p := by
    intro z
    rw [closure_subtype]
    have hsub : Set.range f ⊆ Subtype.val '' Set.range p := by
      rintro _ ⟨x,rfl⟩
      exact ⟨p x, ⟨x,rfl⟩, rfl⟩
    exact closure_mono hsub z.property
  let Q := fun i : I => {x : K | x.val 1 i = true}
  have hc (i : I) : IsClopen (Q i) :=
    (isClopen_discrete {true}).preimage ((Shift.continuous_coord 1 i).comp continuous_subtypeVal)
  have hq : IsCopies s t Q := by
    let _ := Fintype.ofFinite (Sheet (Fin 2))
    apply solves_iff_isCopies.mp
    apply Solves.of_dense (s := p) (fun g x => Subtype.ext (hf g x)) hd (fun _ => isClopen_univ) hc
    have e (i : I) : p ⁻¹' Q i = B i := by
      ext x
      change decide ((1 : Γ)⁻¹ * x ∈ B i) = true ↔ _
      simp
    simp_rw [e, Set.preimage_univ]
    exact solves_iff_isCopies.mpr hB
  refine ⟨I, inferInstance, K, isClosed_closure, ⟨p 1⟩, ?_⟩
  have d := (doubling hc hq).dvd
  norm_num at d
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast d)

/-- Flatten a minimal subsystem back into a closed subset of the full shift. -/
theorem minimal_subshift [Countable Γ] (hg : ¬IsAmenable Γ) :
    ∃ (I : Type) (_ : Fintype I) (N : SubMulAction Γ (Shift Γ I)),
      IsClosed (N : Set (Shift Γ I)) ∧ Nonempty N ∧ MulAction.IsMinimal Γ N ∧ period Γ N = 1 ∧
        ∀ (Y : Type) [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y],
          period Γ (N × Y) = 1 := by
  obtain ⟨I, _, K, hc, hk, hper⟩ := compact_shift hg
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨M, hm, hne, hmin⟩ := exists_minimal_subset (Γ := Γ) (Y := K)
  let p := fun x : M => (x.val.val : Shift Γ I)
  let N : SubMulAction Γ (Shift Γ I) := {
    carrier := Set.range p
    smul_mem' := by
      rintro g _ ⟨x, rfl⟩
      exact ⟨g • x, rfl⟩ }
  let i : M → N := fun x => ⟨p x, Set.mem_range_self x⟩
  have hi : Function.Surjective i := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x, rfl⟩
  have ci : Continuous i := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have sub : ∀ z : N, z.val ∈ K := by
    rintro ⟨_, x, rfl⟩
    exact x.val.property
  let j : C(N,K) := ⟨fun z => ⟨_, sub z⟩, continuous_subtypeVal.subtype_mk _⟩
  have np : period Γ N = 1 := period_one_of_map j (fun _ _ => rfl) hper
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hm.isCompact
  let _ : Nonempty M := hne.to_subtype
  refine ⟨I, inferInstance, N, ?_, Nonempty.map i inferInstance, ⟨?_⟩, np, ?_⟩
  · have cp : Continuous p := continuous_subtypeVal.comp continuous_subtypeVal
    exact (isCompact_range cp).isClosed
  · intro x y
    obtain ⟨u,rfl⟩ := hi x
    obtain ⟨v,rfl⟩ := hi y
    refine map_mem_closure ci (MulAction.dense_orbit Γ u v) ?_
    rintro _ ⟨g,rfl⟩
    exact ⟨g,rfl⟩
  · intro Y _ _ _
    exact period_one_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl) np

/-- A free minimal compact metrizable zero-dimensional space for an infinite
group has no isolated points. -/
theorem cantor_of_free_minimal [Infinite Γ] [Nonempty X] [CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] [MulAction.IsMinimal Γ X] (hf : IsFreeAction Γ X) :
    IsCantor X where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton x hx := by
    have hd : DiscreteTopology X := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro y
      obtain ⟨_, ⟨g,rfl⟩, he⟩ := (MulAction.dense_orbit Γ y).exists_mem_open hx ⟨x,rfl⟩
      have eq : (fun z : X => g • z) ⁻¹' {x} = {y} := by
        ext z
        exact ⟨fun hz => MulAction.injective g (Eq.trans hz (Eq.symm he)), fun h => by
          change z = y at h
          subst z
          exact he⟩
      rw [← eq]
      exact hx.preimage (continuous_const_smul g)
    have : Finite X := finite_of_compact_of_discrete
    have hinj : Function.Injective (fun g : Γ => g • x) := by
      intro g h e
      have eq := hf (h⁻¹ * g) x (by rw [mul_smul, show g • x = h • x from e, inv_smul_smul])
      exact (inv_mul_eq_one.mp eq).symm
    exact (not_infinite_iff_finite.mpr (Finite.of_injective _ hinj)) inferInstance

/-- Taking a minimal closed subsystem of a free period-one model preserves
freeness and period one. -/
theorem minimize [Infinite Γ] [Nonempty X] [CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] (hf : IsFreeAction Γ X) (hp : period Γ X = 1) :
    ∃ M : SubMulAction Γ X, IsClosed (M : Set X) ∧ IsCantor M ∧ IsFreeAction Γ M ∧
      MulAction.IsMinimal Γ M ∧ period Γ M = 1 := by
  obtain ⟨M, hc, hn, hm⟩ := exists_minimal_subset (Γ := Γ) (Y := X)
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
  let _ : MetrizableSpace M := (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ M)).metrizableSpace
  let _ : Nonempty M := hn.to_subtype
  have free : IsFreeAction Γ M := fun g x e => hf g x.val (congrArg Subtype.val e)
  exact ⟨M, hc, cantor_of_free_minimal free, free, hm,
    period_one_of_map ⟨Subtype.val,continuous_subtypeVal⟩ (fun _ _ => rfl) hp⟩

/-- **Theorem D, period one.** Every countable nonamenable group has
a free minimal Cantor action of period one. -/
theorem theoremD_one [Countable Γ] (hg : ¬IsAmenable Γ) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
        (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
      IsFreeAction Γ Z ∧ MulAction.IsMinimal Γ Z ∧ period Γ Z = 1 := by
  classical
  have : Infinite Γ := by
    by_contra! h
    let _ := Fintype.ofFinite Γ
    obtain ⟨_, _, _, he⟩ := exists_symmetric_expansion hg 2
    have h₁ := (he Finset.univ).trans (Finset.card_le_univ _)
    rw [Finset.card_univ] at h₁
    have h₂ : 0 < Fintype.card Γ := Fintype.card_pos
    omega
  obtain ⟨Y, _, _, _, _, hy, _⟩ := rational_free_charge Γ
  obtain ⟨I, _, N, hc, hn, _, _, hp⟩ := minimal_subshift hg
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp hc.isCompact
  let _ : MetrizableSpace N :=
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ N)).metrizableSpace
  have hfree : IsFreeAction Γ (N × Y) := fun g z e => hy g z.2 (congrArg Prod.snd e)
  obtain ⟨M, _, hM, hf, hm, e⟩ := minimize hfree (hp Y)
  exact ⟨M, inferInstance, hM, inferInstance, inferInstance, hf, hm, e⟩

end Paper5.PeriodOne
