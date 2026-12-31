import Paper9.TypeMonoid
import Paper9.CutTheorems

/-! §2.1. Padding by empty sheets places two representatives on one
finite set of sheets. Admissibility can be tested sheet by sheet. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B D E : Stack C}

variable {I : Type} [Finite I] {P : Set (X × I) → Prop}

/-- Admissibility of the slices of a finite stack. -/
def Slices (C : Set X → Prop) (P : Set (X × I) → Prop) :=
  ∀ U, P U ↔ ∀ i, C {x | (x,i) ∈ U}

omit [Finite I] in
lemma decompose (U : Set (X × I)) : U = ⋃ i, {x | (x,i) ∈ U} ×ˢ {i} := by
  ext ⟨x,i⟩
  simp

theorem clopen_slices [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I] :
    Slices (IsClopen : Set X → Prop) (IsClopen : Set (X × I) → Prop) := by
  intro U
  constructor
  · exact fun h i => h.preimage (continuous_id.prodMk continuous_const)
  intro h
  rw [decompose U]
  exact isClopen_iUnion_of_finite fun i => (h i).prod (isClopen_discrete _)

theorem measurable_slices [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] :
    Slices (MeasurableSet : Set X → Prop) (MeasurableSet : Set (X × I) → Prop) := by
  intro U
  constructor
  · exact fun h i => h.preimage (measurable_id.prodMk measurable_const)
  intro h
  rw [decompose U]
  exact MeasurableSet.iUnion fun i => (h i).prod (measurableSet_singleton _)

def stack (U : Set (X × I)) (a : ∀ i, C {x | (x,i) ∈ U}) : Stack C := ⟨I,U,a⟩

def ofSet (law : Law G C) (U : Set (X × I)) (a : ∀ i, C {x | (x,i) ∈ U}) : Monoid law :=
  mk law (stack U a)

/-- Relabeling by an embedding pads every unused sheet by the empty set. -/
theorem pad (law : Law G C) (A : Stack C) (σ : A.I ↪ I) :
    ∃ (U : Set (X × I)) (a : ∀ i, C {x | (x,i) ∈ U}), mk law A = ofSet law U a := by
  let U : Set (X × I) := {p | ∃ i, σ i = p.2 ∧ (p.1,i) ∈ A.carrier}
  have h (x i) : (x,σ i) ∈ U ↔ (x,i) ∈ A.carrier := by
    simp [U,σ.injective.eq_iff]
  have a (j) : C {x | (x,j) ∈ U} := by
    by_cases m : ∃ i, σ i = j
    · obtain ⟨i,rfl⟩ := m
      simp only [h]
      exact A.adm i
    have e : {x | (x,j) ∈ U} = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨i,e,_⟩ => m ⟨i,e⟩
    rw [e]
    simpa using law.compl law.all
  refine ⟨U,a,(mk_eq law (B := stack U a)).mpr (rename G σ h ?_)⟩
  exact fun _ _ ⟨i,e,_⟩ => ⟨i,e⟩

/-- Two arbitrary types have representatives on the same finite stack. -/
theorem common (law : Law G C) (a b : Monoid law) :
    ∃ (I : Type) (_ : Finite I) (U V : Set (X × I))
      (u : ∀ i, C {x | (x,i) ∈ U}) (v : ∀ i, C {x | (x,i) ∈ V}),
      a = ofSet law U u ∧ b = ofSet law V v := by
  refine Quotient.inductionOn₂ (s₁ := equivRel law) (s₂ := equivRel law) a b fun A B => ?_
  obtain ⟨U,u,p⟩ := pad (I := A.I ⊕ B.I) law A ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨V,v,q⟩ := pad (I := A.I ⊕ B.I) law B ⟨Sum.inr,Sum.inr_injective⟩
  exact ⟨_,inferInstance,U,V,u,v,p,q⟩

section
variable [TopologicalSpace X] [ContinuousConstSMul G X]
    [TopologicalSpace I] [DiscreteTopology I]

def ofClopen (G : Type) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (A : Set (X × I)) (a : IsClopen A) : Monoid (clopen_law (G := G) (X := X)) :=
  ofSet clopen_law A ((clopen_slices A).mp a)

theorem exists_clopen (t : Monoid (clopen_law (G := G) (X := X))) :
    ∃ (I : Type) (_ : Finite I) (_ : TopologicalSpace I) (_ : DiscreteTopology I)
      (A : Set (X × I)) (a : IsClopen A), t = ofClopen G A a := by
  refine Quotient.inductionOn (s := equivRel (clopen_law (G := G) (X := X))) t fun A => ?_
  let : TopologicalSpace A.I := ⊥
  let : DiscreteTopology A.I := ⟨rfl⟩
  exact ⟨A.I,inferInstance,inferInstance,inferInstance,A.carrier,
    (clopen_slices A.carrier).mpr A.adm,rfl⟩

/-- Padding by a second Boolean coordinate. -/
theorem pad_clopen (G : Type) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (A : Set (X × I)) (a : IsClopen A)
    (b : IsClopen {p : X × (I × Bool) | (p.1,p.2.1) ∈ A ∧ p.2.2 = false}) :
    ofClopen G A a = ofClopen G _ b := by
  unfold ofClopen ofSet
  apply (mk_eq _).mpr
  apply rename G (show I ↪ I × Bool from ⟨fun i => (i,false), fun _ _ e => (Prod.mk.inj e).1⟩)
  · exact fun x i => ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩
  exact fun x j h => ⟨j.1,Prod.ext rfl h.2.symm⟩

end
end Paper9.Cut.Types
