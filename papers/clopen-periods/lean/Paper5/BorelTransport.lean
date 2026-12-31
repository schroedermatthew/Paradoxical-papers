import Paper5.AllPeriods

/-!
# One Borel action with all the Cantor topologies (§1.2)

The measurable bijections in Theorem B pull back the topologies, leaving
the points, measurable sets and permutations fixed. Equivariant continuous
maps in both directions preserve the period and topological amenability.
-/

namespace Paper5
open TopologicalSpace Paper1

variable {Γ X Y : Type} [Group Γ]

section Conjugacy

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The Cantor property passes to any homeomorphic copy. -/
theorem cantor_of_homeomorph [IsCantor Y] (e : X ≃ₜ Y) : IsCantor X := by
  refine ⟨⟨e.symm (Classical.arbitrary Y)⟩,e.symm.compactSpace,
    e.isEmbedding.metrizableSpace,?_,fun x h => ?_⟩
  · rw [zeroDimensionalSpace_def,e.hasSmallInductiveDimensionLT]
    exact zeroDimensionalSpace_def.mp inferInstance
  exact IsCantor.not_isOpen_singleton (e x) (by simpa using e.isOpen_image.mpr h)

variable [MulAction Γ X] [MulAction Γ Y] [ContinuousConstSMul Γ Y]

/-- An equivariant homeomorphism identifies both the order of the constant
and the existence of the continuous approximate probability fields. -/
theorem conjugate_period [ContinuousConstSMul Γ X]
    (e : X ≃ₜ Y) (he : ∀ (g : Γ) x, e (g • x) = g • e x) :
    period Γ X = period Γ Y ∧
      (TopologicallyAmenable Γ X ↔ TopologicallyAmenable Γ Y) := by
  have hi (g : Γ) (y : Y) : e.symm (g • y) = g • e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  let p : C(X,Y) := ⟨e,e.continuous⟩
  let q : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  exact ⟨Nat.dvd_antisymm (period_dvd_of_map p he) (period_dvd_of_map q hi),
    fun h => h.lift q hi, fun h => h.lift p he⟩

end Conjugacy

/-- A topology on a *fixed* measurable action with the requested period.
Zero denotes infinite period, as in the definition of Theorem B. -/
def PeriodTopology (Γ X : Type) [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    (k : ℕ) (t : TopologicalSpace X) : Prop :=
  letI := t
  IsCantor X ∧ BorelSpace X ∧ ∃ _ : ContinuousConstSMul Γ X,
    period Γ X = k ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X)

/-- Pull back the topology by the given measurable equivalence. The Borel
sets are exactly the old measurable sets since the map and inverse are measurable. -/
theorem transport_topology [MeasurableSpace X] [MulAction Γ X]
    [t : TopologicalSpace Y] [IsCantor Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction Γ Y] [ContinuousConstSMul Γ Y]
    (e : X ≃ᵐ Y) (he : ∀ (g : Γ) x, e (g • x) = g • e x)
    (ha : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ Y) :
    PeriodTopology Γ X (period Γ Y) (t.induced e) := by
  let _ : TopologicalSpace X := t.induced e
  let f : X ≃ₜ Y := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  have hB : BorelSpace X := by
    constructor
    rw [borel_comap,← BorelSpace.measurable_eq (α := Y),e.measurableEmbedding.comap_eq]
  have hC : ContinuousConstSMul Γ X := by
    refine ⟨fun g => f.isInducing.continuous_iff.mpr ?_⟩
    change Continuous fun x : X => e (g • x)
    simp_rw [he]
    exact (continuous_const_smul g).comp f.continuous
  have h := conjugate_period f he
  exact ⟨cantor_of_homeomorph f,hB,hC,h.1,fun g => h.2.mpr (ha g)⟩

private theorem cantor_basis_eq [t : TopologicalSpace X] [IsCantor X] :
    t = generateFrom {s | IsClopen s} :=
  isTopologicalBasis_isClopen.eq_generateFrom

/-- Equal clopen algebras generate equal Cantor topologies. On the same
permutation action the periods must then agree as well. -/
theorem PeriodTopology.eq_of_clopens [MeasurableSpace X] [MulAction Γ X]
    {k l : ℕ} {t u : TopologicalSpace X}
    (ht : PeriodTopology Γ X k t) (hu : PeriodTopology Γ X l u)
    (h : {s | @IsClopen X t s} = {s | @IsClopen X u s}) : k = l := by
  obtain ⟨ct,_,at',pt,_⟩ := ht
  obtain ⟨cu,_,au,pu,_⟩ := hu
  have et := @cantor_basis_eq X t ct
  have eu := @cantor_basis_eq X u cu
  have eq : t = u := et.trans ((congrArg generateFrom h).trans eu.symm)
  subst u
  exact pt.symm.trans pu

/-- Integer functions available for forming differences at this topology. -/
def integerTests (t : TopologicalSpace X) : Set (X → ℤ) :=
  {f | @Continuous X ℤ t _ f}

private theorem clopen_of_tests [t : TopologicalSpace X] (s : Set X) :
    IsClopen s ↔ s.indicator (fun _ => (1 : ℤ)) ∈ integerTests t := by
  classical
  refine ⟨fun h => h.continuous_indicator continuous_const,fun h => ?_⟩
  have c : Continuous (s.indicator (fun _ => (1 : ℤ))) := h
  have hs := (isClopen_discrete ({1} : Set ℤ)).preimage c
  have eq : s.indicator (fun _ => (1 : ℤ)) ⁻¹' {1} = s := by
    ext x
    by_cases hx : x ∈ s <;> simp [Set.indicator,hx]
  exact eq ▸ hs

/-- Equality of the integer tests forces equality of the clopen sets. -/
theorem PeriodTopology.eq_of_tests [MeasurableSpace X] [MulAction Γ X]
    {k l : ℕ} {t u : TopologicalSpace X}
    (ht : PeriodTopology Γ X k t) (hu : PeriodTopology Γ X l u)
    (h : integerTests t = integerTests u) : k = l := by
  apply ht.eq_of_clopens hu
  ext s
  rw [Set.mem_ofPred,Set.mem_ofPred,@clopen_of_tests X t s,@clopen_of_tests X u s,h]

/-- The space, measurable sets and permutations are chosen once, before
the family of Cantor topologies. The clopen algebras and available integer
functions differ between any two periods. -/
def CommonBorelAction (Γ : Type) [Group Γ] : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (_ : MulAction Γ X) (t : ℕ → TopologicalSpace X),
    IsFreeAction Γ X ∧ (∀ k, PeriodTopology Γ X k (t k)) ∧
    Function.Injective (fun k => {s | @IsClopen X (t k) s}) ∧
    Function.Injective (fun k => integerTests (t k))

/-- Transport each finite model to the space of the infinite-period model. -/
theorem Arrows.Models.common_action (h : Arrows.Models Γ (fun k d => d = k)) :
    CommonBorelAction Γ := by
  obtain ⟨A,t,c,m,b,a,s,free,period0,amenable,models⟩ := h
  have all (k : ℕ) : ∃ u, PeriodTopology Γ A k u := by
    by_cases hk : k = 0
    · subst k
      exact ⟨t,c,b,s,period0,amenable⟩
    obtain ⟨Z,τ,_,_,_,_,_,_,p,ha,e,he⟩ := models k (Nat.pos_of_ne_zero hk)
    exact ⟨τ.induced e,p ▸ transport_topology e he ha⟩
  choose top htop using all
  exact ⟨A,m,a,top,free,htop,(fun i j => (htop i).eq_of_clopens (htop j)),
    fun i j => (htop i).eq_of_tests (htop j)⟩

/-- §1.2 after Theorem B, including the optional exact-group clause. -/
theorem theoremB_common_action [Countable Γ] (hg : ¬IsAmenable Γ) :
    CommonBorelAction Γ := (theoremB hg).common_action

end Paper5
