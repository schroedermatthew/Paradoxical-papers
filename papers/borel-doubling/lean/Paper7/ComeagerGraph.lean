import Paper7.ComeagerDoubling
import Paper7.OrderSites

/-! # Paper 7, §13.3. From a Borel partial matching graph to the doubling

The bipartite matching is given directly as two Borel graphs whose left and
right exceptions are meagre. Labels are selected from the prescribed finite
family, even if more than one generator gives the same edge.
-/

open Set Function Filter
namespace Paper7.Comeager

variable {G I Y : Type} [Group G] [Countable G] [Fintype I] [MulAction G Y]
    [TopologicalSpace Y] [ContinuousConstSMul G Y] [BaireSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The graph hypotheses are precisely the matching input to the category argument. -/
theorem from_graph [Nonempty I] (gen : I → G) (Z : Set Y)
    (hz : IsGδ Z) (hm : IsMeagre Zᶜ)
    (inv : ∀ g : G, ∀ x : Y, x ∈ Z → g • x ∈ Z)
    (R : Bool → Set (Z × Z)) (hr : ∀ b, MeasurableSet (R b))
    (step : ∀ b x y, (x,y) ∈ R b → ∃ i, gen i • x.val = y.val)
    (left : ∀ b x y z, (x,y) ∈ R b → (x,z) ∈ R b → y = z)
    (right : ∀ b c x z y, (x,y) ∈ R b → (z,y) ∈ R c → b = c ∧ x = z)
    (hp : ∀ b, IsMeagre {x | ¬∃ y, (x,y) ∈ R b})
    (hq : IsMeagre {y | ¬∃ b x, (x,y) ∈ R b}) :
    ∃ C : Set Y, (∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) ∧ IsGδ C ∧ IsMeagre Cᶜ ∧
      ∃ d : Bool → C → I, (∀ b i, IsOpen {x | d b x = i}) ∧
        Injective (fun p : Bool × C => gen (d p.1 p.2) • p.2.val) ∧
        ∀ y ∈ C, ∃ b x, gen (d b x) • x.val = y := by
  classical
  let v : I → Z → Z := fun i x => ⟨gen i • x.val,inv (gen i) x.val x.property⟩
  have mv (i) : Measurable (v i) :=
    ((continuous_const_smul (gen i)).measurable.comp measurable_subtypeVal).subtype_mk
  let U := fun b i => {x : Z | (x,v i x) ∈ R b}
  have mu (b i) : MeasurableSet (U b i) := (measurable_id.prodMk (mv i)) (hr b)
  let P := fun b => {x : Z | ∃ y, (x,y) ∈ R b}
  have hit (b) (x) (hx : x ∈ P b) : ∃ i, x ∈ U b i := by
    obtain ⟨y,hy⟩ := hx
    obtain ⟨i,hi⟩ := step b x y hy
    refine ⟨i,?_⟩
    change (x,v i x) ∈ R b
    rwa [show v i x = y from Subtype.ext hi]
  have mp (b) : MeasurableSet (P b) := by
    have e : P b = ⋃ i, U b i := by
      ext x
      exact ⟨fun h => mem_iUnion.mpr (hit b x h),fun h => by
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact ⟨_,hi⟩⟩
    rw [e]
    exact MeasurableSet.iUnion (mu b)
  have choose (b) : ∃ a : Z → I, Pairing.BorelChoice a ∧ ∀ x, x ∈ P b → x ∈ U b (a x) := by
    apply Ordering.finite_choice (fun x i => x ∈ P b → x ∈ U b i)
    · intro i
      have e : {x | x ∈ P b → x ∈ U b i} = (P b)ᶜ ∪ U b i := by
        ext x
        simp [imp_iff_not_or]
      rw [e]
      exact (mp b).compl.union (mu b i)
    · intro x
      by_cases hx : x ∈ P b
      · obtain ⟨i,hi⟩ := hit b x hx
        exact ⟨i,fun _ => hi⟩
      exact ⟨Classical.arbitrary I,fun h => (hx h).elim⟩
  choose a ha useEdge using choose
  apply refine_relative gen Z hz hm P {y | ∃ b x, (x,y) ∈ R b} hp hq a
    (fun b i => (mp b).inter (ha b i))
  · rintro ⟨b,x⟩ hx ⟨c,z⟩ hy he
    have e : v (a b x) x = v (a c z) z := Subtype.ext he
    have h₁ : (x,v (a b x) x) ∈ R b := useEdge b x hx
    rw [e] at h₁
    obtain ⟨e₁,e₂⟩ := right _ _ _ _ _ h₁ (useEdge c z hy)
    exact Prod.ext e₁ e₂
  · rintro y ⟨b,x,h⟩
    have hx : x ∈ P b := ⟨y,h⟩
    have he := left b x (v (a b x) x) y (useEdge b x hx) h
    exact ⟨b,x,hx,congrArg Subtype.val he⟩

/-- Proposition 4's doubling assertion, with the partial matching as input. -/
theorem graphical_doubling [Nonempty I] (gen : I → G) (Z : Set Y)
    (hz : IsGδ Z) (hm : IsMeagre Zᶜ)
    (inv : ∀ g : G, ∀ x : Y, x ∈ Z → g • x ∈ Z)
    (R : Bool → Set (Z × Z)) (hr : ∀ b, MeasurableSet (R b))
    (step : ∀ b x y, (x,y) ∈ R b → ∃ i, gen i • x.val = y.val)
    (left : ∀ b x y z, (x,y) ∈ R b → (x,z) ∈ R b → y = z)
    (right : ∀ b c x z y, (x,y) ∈ R b → (z,y) ∈ R c → b = c ∧ x = z)
    (hp : ∀ b, IsMeagre {x | ¬∃ y, (x,y) ∈ R b})
    (hq : IsMeagre {y | ¬∃ b x, (x,y) ∈ R b}) :
    ∃ (C : Set Y) (hc : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C),
      IsGδ C ∧ IsMeagre Cᶜ ∧ SingleMoves gen C hc := by
  obtain ⟨C,hc,hg,hme,d,hd,hi,hs⟩ :=
    from_graph gen Z hz hm inv R hr step left right hp hq
  exact ⟨C,hc,hg,hme,single_moves gen C hc d hd hi hs⟩

end Paper7.Comeager
