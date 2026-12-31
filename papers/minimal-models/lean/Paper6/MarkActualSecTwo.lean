import Paper6.BaseLimit
import Paper5.FixedDefect

/-! # Finite observations and extension by zero and charge projection in §§2.1–2.2 -/

namespace Paper6.Base
open Set Topology TopologicalSpace

variable {T : Type} {D : T → Type} [∀ i, TopologicalSpace (D i)]
    [∀ i, Finite (D i)] [∀ i, DiscreteTopology (D i)]

omit [∀ i, DiscreteTopology (D i)] in
/-- Compactness converts the relative cylinders of constancy into a
single finite observation on X. -/
theorem finite_test {X : Set (∀ i, D i)} (hx : IsClosed X) (f : C(X,ℤ)) :
    ∃ S : Finset T, ∀ x y : X, (∀ i ∈ S, x.val i = y.val i) → f x = f y := by
  classical
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hx.isCompact
  have cover (x : X) : ∃ I : Finset T, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, ∀ y : X, (∀ i ∈ I, z.val i = y.val i) → f z = f y := by
    obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp
      ((isOpen_discrete {f x}).preimage f.continuous)
    have hxo : x.val ∈ O := by
      change x ∈ (Subtype.val ⁻¹' O : Set X)
      rw [he]
      exact rfl
    obtain ⟨I,A,hA,hs⟩ := isOpen_pi_iff.mp ho x.val hxo
    refine ⟨I,Subtype.val ⁻¹' ((I : Set T).pi A),
      (isOpen_set_pi I.finite_toSet fun i hi => (hA i hi).1).preimage continuous_subtypeVal,
      fun i hi => (hA i hi).2,?_⟩
    intro z hz y eq
    have mem (w : X) (hw : w.val ∈ (I : Set T).pi A) : f w = f x := by
      have : w ∈ (Subtype.val ⁻¹' O : Set X) := hs hw
      rw [he] at this
      exact this
    exact (mem z hz).trans (mem y fun i hi => eq i hi ▸ hz i hi).symm
  choose I U hU hu hs using cover
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  refine ⟨t.biUnion I,fun x y eq => ?_⟩
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact hs z x hx y (fun i hi => eq i (Finset.mem_biUnion.mpr ⟨z,hz,hi⟩))

/-- §2.1. The extension on a used pattern is the common value there.
An unused pattern receives zero, even when X is empty. -/
theorem finite_observations_zero {X : Set (∀ i, D i)} (hx : IsClosed X) (f : C(X,ℤ)) :
    (range f).Finite ∧ (∀ k, IsClopen (f ⁻¹' {k})) ∧
    ∃ (F : C((∀ i, D i),ℤ)) (S : Finset T), (∀ x : X, F x.val = f x) ∧
      (∀ x y, (∀ i ∈ S, x i = y i) → F x = F y) ∧
      ∀ y, (¬∃ x : X, ∀ i ∈ S, x.val i = y i) → F y = 0 := by
  classical
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hx.isCompact
  obtain ⟨S,hS⟩ := finite_test hx f
  let obs : (∀ i, D i) → (∀ i : S, D i) := fun x i => x i
  let read := fun z : (∀ i : S, D i) =>
    if h : ∃ x : X, obs x.val = z then f h.choose else 0
  have hc : Continuous obs := continuous_pi fun i => continuous_apply i.val
  let F : C((∀ i, D i),ℤ) := ⟨read ∘ obs, continuous_of_discreteTopology.comp hc⟩
  refine ⟨(isCompact_range f.continuous).finite_of_discrete,
    fun k => (isClopen_discrete {k}).preimage f.continuous,F,S,?_,?_,?_⟩
  · intro x
    have h : ∃ y : X, obs y.val = obs x.val := ⟨x,rfl⟩
    change read (obs x.val) = f x
    rw [show read (obs x.val) = _ from dite_eq_left h]
    exact hS _ _ fun i hi => congrFun h.choose_spec ⟨i,hi⟩
  · intro x y eq
    exact congrArg read (show obs x = obs y by funext i; exact eq _ i.property)
  intro y hy
  have h : ¬∃ x : X, obs x.val = obs y := by
    rintro ⟨x,e⟩
    exact hy ⟨x, fun i hi => congrFun e ⟨i,hi⟩⟩
  exact dite_eq_right h

omit [∀ i, DiscreteTopology (D i)] in
/-- Each level is a finite union of relative cylinders determined by
the same set of coordinates, including the empty union for a missing level. -/
theorem relative_cylinders {X : Set (∀ i, D i)} (hx : IsClosed X) (f : C(X,ℤ)) :
    ∃ S : Finset T, ∀ k : ℤ, ∃ P : Finset (∀ i : S, D i),
      f ⁻¹' {k} = ⋃ p ∈ P, {x : X | ∀ i : S, x.val i = p i} := by
  classical
  obtain ⟨S,hS⟩ := finite_test hx f
  let _ := Fintype.ofFinite (∀ i : S, D i)
  let obs := fun x : X => fun i : S => x.val i
  refine ⟨S, fun k => ⟨Finset.univ.filter (fun p => ∃ x : X, f x = k ∧ obs x = p), ?_⟩⟩
  ext x
  simp only [mem_preimage,mem_singleton_iff,mem_iUnion,Finset.mem_filter,Finset.mem_univ,
    true_and,exists_prop,mem_ofPred_eq]
  constructor
  · exact fun e => ⟨obs x,⟨x,e,rfl⟩,fun _ => rfl⟩
  rintro ⟨_,⟨y,ey,rfl⟩,e⟩
  exact (hS _ _ fun i hi => e ⟨i,hi⟩).trans ey

/-- §2.1. A closed subset of a compact zero-dimensional space
admits extensions even without product coordinates. -/
theorem closed_extension {W : Type} [TopologicalSpace W] [CompactSpace W]
    [T2Space W] [TotallyDisconnectedSpace W]
    {X : Set W} (hx : IsClosed X) (f : C(X,ℤ)) :
    ∃ F : C(W,ℤ), ∀ x : X, F x.val = f x := by
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hx.isCompact
  let j : C(X,W) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨F,hF⟩ := Paper5.Fixed.extend_map j Subtype.val_injective f
  exact ⟨F,fun x => DFunLike.congr_fun hF x⟩

/-- §2.2. The projection against an integer charge fixes every function
of the first variable. Each slice is a constant. -/
theorem project_fst {Γ Z K : Type} [Group Γ] [TopologicalSpace Z]
    [TopologicalSpace K] [CompactSpace K] [MulAction Γ K] [ContinuousConstSMul Γ K]
    (μ : Paper5.Charge Γ K ℤ) (f : C(Z,ℤ)) :
    μ.project (f.comp ⟨Prod.fst,continuous_fst⟩ : C(Z × K,ℤ)) = f := by
  ext z
  change μ.val (ContinuousMap.const K (f z)) = f z
  have eq : ContinuousMap.const K (f z) = f z • (1 : C(K,ℤ)) := by
    ext x
    simp
  rw [eq,map_zsmul,μ.unit,smul_eq_mul,mul_one]

end Paper6.Base
