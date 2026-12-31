import Paper5.ExtensionExact

/-!
# The subshift clause of Theorem D

One finite observation records all summands in the equation for the
period on the minimal base. Coding this observation along orbits gives
a finite-alphabet factor. Passing to the factor keeps the upper bound,
and pulling the equations back keeps the lower bound, also on products.
-/

namespace Paper5.Reduction
open Classical Paper1 TopologicalSpace

variable {G B Z : Type} [Group G] [TopologicalSpace B] [MulAction G B]
  [ContinuousConstSMul G B]

theorem observe {f : C(B,ℤ)} (hf : f ∈ differences G B) :
    ∃ F : Finset C(B,ℤ), ∀ (Y : Type) [TopologicalSpace Y] [MulAction G Y]
      [ContinuousConstSMul G Y] (p : C(B,Y)), (∀ (g : G) x, p (g • x) = g • p x) →
      (∀ h ∈ F, ∃ l : C(Y,ℤ), ∀ x, l (p x) = h x) →
      ∃ r ∈ differences G Y, ∀ x, r (p x) = f x := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨g,h,rfl⟩ := hf
    refine ⟨{h},fun Y _ _ _ p he hi => ?_⟩
    obtain ⟨l,hl⟩ := hi h (Finset.mem_singleton_self _)
    exact ⟨_,sub_pull_mem g l,fun x => by simp [← he,hl]⟩
  | zero => exact ⟨∅,fun Y _ _ _ p _ _ => ⟨_,(differences G Y).zero_mem,fun _ => rfl⟩⟩
  | add f g _ _ ih ik =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨T,hT⟩ := ik
    refine ⟨F ∪ T,fun Y _ _ _ p he hi => ?_⟩
    obtain ⟨r,hr,er⟩ := hF Y p he (fun h t => hi h (Finset.mem_union_left _ t))
    obtain ⟨s,hs,es⟩ := hT Y p he (fun h t => hi h (Finset.mem_union_right _ t))
    exact ⟨_,(differences G Y).add_mem hr hs,fun _ => by simp [er,es]⟩
  | neg f _ ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨F,fun Y _ _ _ p he hi => ?_⟩
    obtain ⟨r,hr,er⟩ := hF Y p he hi
    exact ⟨_,(differences G Y).neg_mem hr,fun _ => by simp [er]⟩

variable [Nonempty B] [CompactSpace B] [MulAction.IsMinimal G B]

theorem record (G : Type) [Group G] [MulAction G B] [ContinuousConstSMul G B]
    (F : Finset C(B,ℤ)) :
    ∃ (I : Type) (_ : Fintype I) (q : C(B,Shift G I)),
      (∀ (g : G) x, q (g • x) = g • q x) ∧
      ∀ h ∈ F, ∃ l : C(Shift G I,ℤ), ∀ x, l (q x) = h x := by
  let a (x : B) (i : F) := i.val x
  have loc : IsLocallyConstant a := locallyConstant_pi
    (fun i => (IsLocallyConstant.iff_continuous _).mpr i.val.continuous)
  let I := Set.range a
  let _ : Fintype I := loc.range_finite.fintype
  let _ : Nonempty I := (Set.range_nonempty a).to_subtype
  let u (x : B) : I := ⟨a x,Set.mem_range_self _⟩
  let j (i : I) := fun t : I => decide (t = i)
  have inj : Function.Injective j := by
    intro r s h
    simpa [j] using congrFun h r
  have hu : IsLocallyConstant u := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [loc.eventually_eq x] with y hy
    exact Subtype.ext hy
  let q : C(B,Shift G I) :=
    ⟨fun x g => j (u (g⁻¹ • x)),
      continuous_pi fun g => ((hu.comp j).continuous.comp (continuous_const_smul g⁻¹))⟩
  refine ⟨I,inferInstance,q,fun g x => ?_,fun h hh => ?_⟩
  · funext t k
    change j (u (t⁻¹ • g • x)) k = j (u ((g⁻¹ * t)⁻¹ • x)) k
    rw [mul_inv_rev,inv_inv,mul_smul]
  · let d (f : I → Bool) := (Function.invFun j f).val ⟨h,hh⟩
    have c : Continuous (fun z : Shift G I => z 1) :=
      continuous_pi fun i => Shift.continuous_coord 1 i
    refine ⟨⟨fun z => d (z 1),(show Continuous d from continuous_of_discreteTopology).comp c⟩,fun x => ?_⟩
    change (Function.invFun j (j (u ((1:G)⁻¹ • x)))).val _ = _
    rw [inv_one,one_smul,Function.leftInverse_invFun inj _]

theorem factor :
    ∃ (I : Type) (_ : Fintype I) (N : SubMulAction G (Shift G I)),
      IsClosed (N : Set (Shift G I)) ∧ Nonempty N ∧ MulAction.IsMinimal G N ∧
      period G N = period G B ∧ ∃ p : C(B,N), ∀ (g : G) x, p (g • x) = g • p x := by
  obtain ⟨F,hF⟩ := observe (period_mem G B)
  obtain ⟨I,t,q,he,h⟩ := record G F
  let N : SubMulAction G (Shift G I) :=
    { carrier := Set.range q
      smul_mem' := by
        rintro g _ ⟨x,rfl⟩
        exact ⟨_,he g x⟩ }
  let p : C(B,N) := ⟨fun x => ⟨q x,Set.mem_range_self x⟩,q.continuous.subtype_mk _⟩
  have hp (g : G) (x : B) : p (g • x) = g • p x := Subtype.ext (he g x)
  have onto : Function.Surjective p := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  refine ⟨I,t,N,(isCompact_range q.continuous).isClosed,Nonempty.map p inferInstance,
    ⟨?_⟩,Nat.dvd_antisymm ?_ (period_dvd_of_map p hp),p,hp⟩
  · intro x y
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    apply map_mem_closure p.continuous (MulAction.dense_orbit G u v)
    rintro _ ⟨g,rfl⟩
    exact ⟨g,(hp g u).symm⟩
  · have hi (f) (hf : f ∈ F) : ∃ l : C(N,ℤ), ∀ x, l (p x) = f x := by
      obtain ⟨l,hl⟩ := h f hf
      exact ⟨⟨fun z => l z.val,l.continuous.comp continuous_subtypeVal⟩,hl⟩
    obtain ⟨r,hr,eq⟩ := hF N p hp hi
    have eq' : r = period G B • (1 : C(N,ℤ)) := by
      ext y
      obtain ⟨x,rfl⟩ := onto y
      simpa using eq x
    exact (period_dvd_nat G N _).mpr (eq' ▸ hr)

end Paper5.Reduction
