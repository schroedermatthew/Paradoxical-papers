import Paper7.Comeager

/-! # Paper 7, §13.3. Projecting all three exceptional sets

The partial matching may initially be defined only on the regular part Z.
The open representatives and the final invariant set are taken in the
ambient space. No invariance of the three matched subsets is assumed.
-/

open Set Function Filter
namespace Paper7.Comeager

variable {G I Y : Type} [Group G] [Countable G] [Fintype I] [MulAction G Y]
    [TopologicalSpace Y] [ContinuousConstSMul G Y] [BaireSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y]

omit [BaireSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem project {Z : Set Y} (hZ : IsMeagre Zᶜ) {A : Set Z} (ha : IsMeagre Aᶜ) :
    IsMeagre (Subtype.val '' A)ᶜ := by
  apply (hZ.union ha.image_val).mono
  intro y hy
  by_cases h : y ∈ Z
  · exact .inr ⟨⟨y,h⟩,fun hm => hy ⟨_,hm,rfl⟩,rfl⟩
  · exact .inl h

theorem refine_relative [Nonempty I] (gen : I → G) (Z : Set Y)
    (hz : IsGδ Z) (hm : IsMeagre Zᶜ)
    (P : Bool → Set Z) (Q : Set Z) (hp : ∀ b, IsMeagre (P b)ᶜ) (hq : IsMeagre Qᶜ)
    (a : Bool → Z → I) (ha : ∀ b i, MeasurableSet {x | x ∈ P b ∧ a b x = i})
    (hi : InjOn (fun p : Bool × Z => gen (a p.1 p.2) • p.2.val) {p | p.2 ∈ P p.1})
    (hs : ∀ y ∈ Q, ∃ b x, x ∈ P b ∧ gen (a b x) • x.val = y.val) :
    ∃ C : Set Y, (∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) ∧ IsGδ C ∧ IsMeagre Cᶜ ∧
      ∃ d : Bool → C → I, (∀ b i, IsOpen {x | d b x = i}) ∧
        Injective (fun p : Bool × C => gen (d p.1 p.2) • p.2.val) ∧
        ∀ y ∈ C, ∃ b x, gen (d b x) • x.val = y := by
  classical
  let t : Bool → Y → I := fun b x =>
    if h : x ∈ Z then a b ⟨x,h⟩ else Classical.arbitrary I
  have eval (b) (x : Z) : t b x.val = a b x := by
    dsimp only [t]
    rw [dite_eq_left x.property]
  apply refine_matching gen (fun b => Subtype.val '' P b) (Subtype.val '' Q)
    (fun b => project hm (hp b)) (project hm hq) t
  · intro b i
    have e : {x | x ∈ Subtype.val '' P b ∧ t b x = i} =
        Subtype.val '' {x | x ∈ P b ∧ a b x = i} := by
      ext x
      constructor
      · rintro ⟨⟨z,hz',rfl⟩,eq⟩
        exact ⟨z,⟨hz',(eval b z).symm.trans eq⟩,rfl⟩
      · rintro ⟨z,⟨hz',eq⟩,rfl⟩
        exact ⟨⟨z,hz',rfl⟩,(eval b z).trans eq⟩
    rw [e]
    exact (MeasurableEmbedding.subtypeVal hz.measurableSet).measurableSet_image' (ha b i)
  · rintro ⟨b,x⟩ hx ⟨c,y⟩ hy h
    change x ∈ Subtype.val '' P b at hx
    change y ∈ Subtype.val '' P c at hy
    obtain ⟨z,hz',rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    change gen (t b z.val) • z.val = gen (t c w.val) • w.val at h
    rw [eval,eval] at h
    have eq := hi (x₁ := (b,z)) (x₂ := (c,w)) hz' hw h
    exact congrArg (fun p : Bool × Z => (p.1,p.2.val)) eq
  · rintro _ ⟨z,hz',rfl⟩
    obtain ⟨b,x,hx,he⟩ := hs z hz'
    exact ⟨b,x.val,⟨x,hx,rfl⟩,by rwa [eval]⟩

end Paper7.Comeager
