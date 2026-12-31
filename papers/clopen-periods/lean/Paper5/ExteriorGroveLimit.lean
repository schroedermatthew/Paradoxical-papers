import Paper5.ReductionStages

/-!
# The flow subshift in Theorem D (§§12.4 and 15)

Every vertex carries the tuple of values on its incident steps. This
finite alphabet is written in the Boolean coordinates of Paper 1.
The alphabet map is injective, so the entire flow space is retained.
-/

noncomputable section
namespace Paper5.Reduction
open Paper1 TopologicalSpace Classical

variable {G B Z I : Type} [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] {S : Finset G} {k : ℕ} {M : ℤ}

/-- Alphabet relabeling preserves the space, its minimality and its
period. We may multiply the free factor by a trivial Cantor action. -/
theorem shift_image [Countable G] [Infinite G] [Nonempty B] [CompactSpace B]
    [MulAction.IsMinimal G B] [Nonempty Z] [CompactSpace Z] [MetrizableSpace Z]
    [ZeroDimensionalSpace Z] (hf : IsFreeAction G Z) (hp : period G B = k)
    (hz : period G (B × Z) = k) (q : C(B,Shift G I)) (inj : Function.Injective q)
    (he : ∀ (g : G) x, q (g • x) = g • q x) :
    ∃ N : SubMulAction G (Shift G I), (N : Set (Shift G I)) = Set.range q ∧
      IsClosed (N : Set (Shift G I)) ∧ Nonempty N ∧ MulAction.IsMinimal G N ∧
      period G N = k ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X)
        (_ : MulAction G X) (_ : ContinuousConstSMul G X),
        IsFreeAction G X ∧ period G (N × X) = k := by
  let N : SubMulAction G (Shift G I) :=
    { carrier := Set.range q
      smul_mem' := by
        rintro g _ ⟨x,rfl⟩
        exact ⟨_,he g x⟩ }
  let p : C(B,N) := ⟨fun x => ⟨q x,Set.mem_range_self x⟩,q.continuous.subtype_mk _⟩
  have eqv (g : G) (x : B) : p (g • x) = g • p x := Subtype.ext (he g x)
  have bij : Function.Bijective p := by
    refine ⟨fun _ _ e => inj (congrArg Subtype.val e),?_⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e : B ≃ₜ N :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p bij) p.continuous
  have hp' : period G N = k := by
    rw [← hp]
    apply Nat.dvd_antisymm _ (period_dvd_of_map p eqv)
    apply period_dvd_of_map e.symm.toContinuousMap
    intro g y
    apply e.injective
    change e (e.symm (g • y)) = e (g • e.symm y)
    rw [e.apply_symm_apply,show e (g • e.symm y) = g • e (e.symm y) from eqv _ _,
      e.apply_symm_apply]
  obtain ⟨V,v,c,_,_,_,_⟩ := rational_free_charge G
  let _ : MulAction G V := { smul := fun _ x => x, one_smul := fun _ => rfl,
                             mul_smul := fun _ _ _ => rfl }
  let _ : ContinuousConstSMul G V := ⟨fun _ => continuous_id⟩
  let X := V × Z
  let y : V := Classical.arbitrary V
  have hx : IsFreeAction G X := fun g z h => hf g z.2 (congrArg Prod.snd h)
  refine ⟨N,rfl,(isCompact_range q.continuous).isClosed,Nonempty.map p inferInstance,
    ⟨?_⟩,hp',X,inferInstance,isCantor_prod_left V Z,inferInstance,inferInstance,hx,?_⟩
  · intro u v
    obtain ⟨a,rfl⟩ := bij.2 u
    obtain ⟨b,rfl⟩ := bij.2 v
    apply map_mem_closure p.continuous (MulAction.dense_orbit G a b)
    rintro _ ⟨g,rfl⟩
    exact ⟨g,(eqv g a).symm⟩
  have u : period G (N × X) ∣ period G N :=
    period_dvd_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl)
  apply Nat.dvd_antisymm (u.trans (dvd_of_eq hp'))
  rw [← hz]
  let w : C(B × Z,N × X) := ⟨fun a => (p a.1,y,a.2),
    (p.continuous.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)⟩
  exact period_dvd_of_map w (fun g a => Prod.ext (eqv g a.1) rfl)

abbrev FlowAlphabet (S : Finset G) (M : ℤ) := ↥S × Set.Icc (-M) M

def flowLetters (A : Stage S k M) : C(A,Shift G (FlowAlphabet S M)) :=
  ⟨fun x v i => decide (x.val.val v i.1.val = i.2),by
    refine continuous_pi fun v => continuous_pi fun i => ?_
    have h : Continuous (fun x : A => x.val.val v i.1.val) :=
      (continuous_apply _).comp ((FlowSpace.continuous_at_vertex _).comp continuous_subtypeVal)
    exact (show Continuous (fun a => decide (a = i.2)) from continuous_of_discreteTopology).comp h⟩

theorem flowLetters_injective (A : Stage S k M) : Function.Injective (flowLetters A) := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  funext v s
  by_cases hs : s ∈ S
  · have h := congrFun (congrFun e v) (⟨s,hs⟩,y.val.val v s)
    change decide (x.val.val v s = y.val.val v s) = decide (y.val.val v s = y.val.val v s) at h
    simpa using h
  exact Subtype.ext ((x.val.property.1 v s hs).trans (y.val.property.1 v s hs).symm)

/-- The finite-stage hypotheses yield a minimal subshift of flows,
with the same period after product with a free Cantor action. -/
theorem flow_subshift [Countable G] [Infinite G] [Nonempty Z] [CompactSpace Z]
    [MetrizableSpace Z] [ZeroDimensionalSpace Z]
    (hf : IsFreeAction G Z) (symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {Y : Set (Stage S k M)} (h : Retains Z Y) : Subshift G k := by
  obtain ⟨A,cl,ne,min,p,q,_⟩ := retained_limit symm h
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp cl.isCompact
  obtain ⟨N,_,hN⟩ := shift_image hf p q (flowLetters A) (flowLetters_injective A)
    (fun _ _ => rfl)
  exact ⟨FlowAlphabet S M,inferInstance,N,hN⟩

end Paper5.Reduction
