import Paper7.ComeagerRelative

/-! # Paper 7, §13.3. The relatively clopen doubling as a tagged bijection

Use the same dispatch map as the rest of Paper 7. The witness retains
the prescribed finite alphabet of single generators.
-/

open Set Function Filter
namespace Paper7.Comeager

variable {G I Y : Type} [Group G] [Countable G] [Fintype I] [MulAction G Y]
    [TopologicalSpace Y] [ContinuousConstSMul G Y] [BaireSpace Y]

/-- Restriction of the given action to an invariant subset. -/
@[instance_reducible] def action (C : Set Y) (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) :
    MulAction G C where
  smul g x := ⟨g • x.val,inv g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

/-- A clopen rearrangement with the additional restriction to single generators. -/
def SingleMoves (gen : I → G) (C : Set Y)
    (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) : Prop :=
  letI := action C inv
  ∃ l : Code G C 2 1, (range l).Finite ∧ IsLocallyConstant l ∧
    Bijective (dispatch l) ∧ ∀ p, (l p).1 ∈ range gen

omit [Countable G] [Fintype I] [ContinuousConstSMul G Y] [BaireSpace Y] in
theorem SingleMoves.clopen {gen : I → G} {C : Set Y}
    {inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C} (h : SingleMoves gen C inv) :
    letI := action C inv
    ClopenEquiv G C 2 1 := by
  obtain ⟨l,hf,hl,hb,_⟩ := h
  exact ⟨l,hf,hl,hb⟩

omit [Countable G] [ContinuousConstSMul G Y] [BaireSpace Y] in
theorem single_moves (gen : I → G) (C : Set Y)
    (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) (d : Bool → C → I)
    (hd : ∀ b i, IsOpen {x | d b x = i})
    (hi : Injective (fun p : Bool × C => gen (d p.1 p.2) • p.2.val))
    (hs : ∀ y ∈ C, ∃ b x, gen (d b x) • x.val = y) :
    SingleMoves gen C inv := by
  let := action C inv
  let e : Fin 2 ≃ Bool := Fintype.equivOfCardEq (by decide)
  let t : C × Fin 2 → I := fun p => d (e p.2) p.1
  let l : Code G C 2 1 := fun p => (gen (t p),0)
  have ht : IsLocallyConstant t := by
    let _ : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    apply (IsLocallyConstant.iff_continuous t).mpr
    apply continuous_prod_of_discrete_right.mpr
    intro j
    have h : IsLocallyConstant (d (e j)) := IsLocallyConstant.iff_isOpen_fiber.mpr (hd _)
    exact h.continuous
  refine ⟨l,(Set.finite_range (fun i => (gen i,(0 : Fin 1)))).subset ?_,
    ht.comp (fun i => (gen i,0)),⟨?_,?_⟩,fun p => ⟨t p,rfl⟩⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨t p,rfl⟩
  · rintro ⟨x,i⟩ ⟨z,j⟩ h
    have he := hi (a₁ := (e i,x)) (a₂ := (e j,z))
      (congrArg (fun p : C × Fin 1 => p.1.val) h)
    exact Prod.ext (Prod.mk.inj he).2 (e.injective (Prod.mk.inj he).1)
  · rintro ⟨y,j⟩
    obtain ⟨b,x,hx⟩ := hs y y.property
    refine ⟨(x,e.symm b),Prod.ext (Subtype.ext ?_) (Subsingleton.elim _ _)⟩
    change gen (d (e (e.symm b)) x) • x.val = y.val
    rwa [e.apply_symm_apply]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Proposition 4 from the Borel matching, with all three exceptional sets
given in the regular subspace Z. -/
theorem doubling [Nonempty I] (gen : I → G) (Z : Set Y)
    (hz : IsGδ Z) (hm : IsMeagre Zᶜ)
    (P : Bool → Set Z) (Q : Set Z) (hp : ∀ b, IsMeagre (P b)ᶜ) (hq : IsMeagre Qᶜ)
    (a : Bool → Z → I) (ha : ∀ b i, MeasurableSet {x | x ∈ P b ∧ a b x = i})
    (hi : InjOn (fun p : Bool × Z => gen (a p.1 p.2) • p.2.val) {p | p.2 ∈ P p.1})
    (hs : ∀ y ∈ Q, ∃ b x, x ∈ P b ∧ gen (a b x) • x.val = y.val) :
    ∃ (C : Set Y) (inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C),
      IsGδ C ∧ IsMeagre Cᶜ ∧ SingleMoves gen C inv := by
  obtain ⟨C,inv,hg,hme,d,hd,hin,hsur⟩ := refine_relative gen Z hz hm P Q hp hq a ha hi hs
  exact ⟨C,inv,hg,hme,single_moves gen C inv d hd hin hsur⟩

end Paper7.Comeager
