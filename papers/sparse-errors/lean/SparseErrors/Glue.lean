import SparseErrors.Borel

/-! # §5.2. Glue increasing exhaustions along an invariant Borel partition -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


theorem Hyperfinite.glue {E : X → X → Prop} (c : X → ℕ) (mc : Measurable c)
    (stable : ∀ x y, E x y → c x = c y)
    (parts : ∀ i, Hyperfinite (fun x y : {z // c z = i} => E x.val y.val)) : Hyperfinite E := by
  choose J h using parts
  let R (n : ℕ) (x y : X) := ∃ i, ∃ a : c x = i, ∃ b : c y = i,
    J i n ⟨x,a⟩ ⟨y,b⟩
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨fun x => ⟨c x,rfl,rfl,((h _).eqv n).refl _⟩,?_,?_⟩
    · rintro x y ⟨i,a,b,t⟩
      exact ⟨i,b,a,((h _).eqv n).symm t⟩
    rintro x y z ⟨i,a,b,t⟩ ⟨j,d,e,u⟩
    obtain rfl : i = j := b.symm.trans d
    exact ⟨i,a,e,((h _).eqv n).trans t u⟩
  · intro n
    unfold BorelRel
    apply Measurable.setOf
    apply Measurable.exists
    intro i
    let V := {x | c x = i}
    have emb := MeasurableEmbedding.subtypeVal
      (show MeasurableSet V from (mc.eq measurable_const).setOf)
    let W := Prod.map (fun a : V => a.val) (fun b : V => b.val) ''
      {p : V × V | J i n p.1 p.2}
    have mw : MeasurableSet W := (emb.prodMap emb).measurableSet_image' ((h i).borel n)
    have eq : (fun z : X × X => ∃ a : c z.1 = i, ∃ b : c z.2 = i,
        J i n ⟨z.1,a⟩ ⟨z.2,b⟩) = fun z => z ∈ W := by
      funext z
      apply propext
      constructor
      · rintro ⟨a,b,t⟩
        exact ⟨(⟨_,a⟩,⟨_,b⟩),t,rfl⟩
      rintro ⟨⟨x,y⟩,t,rfl⟩
      exact ⟨x.prop,y.prop,t⟩
    rw [eq]
    exact mw.mem
  · intro n x
    apply (((h (c x)).finite n ⟨x,rfl⟩).image Subtype.val).subset
    rintro y ⟨i,a,b,t⟩
    subst i
    exact ⟨⟨y,b⟩,t,rfl⟩
  · rintro n m le x y ⟨i,a,b,t⟩
    exact ⟨i,a,b,(h i).inc n m le _ _ t⟩
  intro x y
  constructor
  · intro e
    have b := (stable x y e).symm
    obtain ⟨n,t⟩ := ((h (c x)).covers ⟨x,rfl⟩ ⟨y,b⟩).mp e
    exact ⟨n,_,rfl,b,t⟩
  rintro ⟨n,i,a,b,t⟩
  exact ((h i).covers ⟨x,a⟩ ⟨y,b⟩).mpr ⟨n,t⟩

end SparseErrors
