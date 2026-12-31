import Paper5.GroveDescends
import Paper5.GroveTravel
import Paper5.Ends

/-!
# Proposition 8, choosing ends over a charged base

Pull the forest back to the product with the torsion factor.
The extra coordinate only separates finite stabilizers. Components
and their ranks are unchanged, so the mixing argument applies on
the same infinite set of vertices for every point of that factor.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L) (Y : Type) [TopologicalSpace Y] [MulAction Γ Y]

/-- A family of type k has no inactive vertices. -/
def TypeK (k : ℤ) : Prop := ∀ x v, F.active x v ∧ F.rank v x = k

/-- The family on X × Y obtained from the family on X. -/
def lift : Family Γ (X × Y) L where
  edge z := F.edge z.1
  nbr := F.nbr
  bound := F.bound
  cl v w := (F.cl v w).preimage continuous_fst
  eqv g z := F.eqv g z.1
  asymm := F.asymm
  enough := F.enough
  leaf_away z := F.leaf_away z.1

/-- The choices of ends on the enlarged base project to the original
choices, and the projection keeps the auxiliary coordinate separately. -/
def split : C((F.lift Y).Whole,F.Whole × Y) where
  toFun z := (⟨⟨(z.val.val.1.1,z.val.val.2),z.val.property⟩,z.property⟩,z.val.val.1.2)
  continuous_toFun := by
    have h : Continuous fun z : (F.lift Y).Whole => z.val.val :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (((h.fst.fst.prodMk h.snd).subtype_mk _).subtype_mk _).prodMk h.fst.snd

theorem split_smul (g : Γ) (z : (F.lift Y).Whole) :
    F.split Y (g • z) = g • F.split Y z := rfl

variable {F Y} {k m : ℤ}

theorem Linked.lift {x : X} {v w : V Γ L} (h : F.Linked x v w) (y : Y) :
    (F.lift Y).Linked (x,y) v w := by
  induction h with
  | self => exact .self
  | edge _ he ih => exact ih.edge he

variable [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y] [Fintype L]

theorem descended_of_choice (ht : F.TypeK k) (hd : (F.lift Y).Descends)
    (hm : m • (1 : C(F.Whole × Y,ℤ)) ∈ differences Γ _) :
    Forest.Descended Γ X Y L k m := by
  let c := m • (1 : C(X × Y,ℤ))
  have he : (c.comp (F.lift Y).stopProj).comp (F.lift Y).includeWhole ∈ differences Γ _ :=
    differences_pullback (F.split Y) (F.split_smul Y) hm
  obtain ⟨a,eqv,_,same,rel⟩ := hd c he
  let b := fun l => a (V.mk 1 l)
  refine ⟨b,?_,?_⟩
  · intro x l
    let p := V.mk (1 : Γ) l
    let π := fun v : V Γ L => (v.pos,v.layer)
    have hi : Function.Injective π := by
      rintro ⟨g,i⟩ ⟨h,j⟩ e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    refine ⟨_,(linked_infinite (ht x p).1).image hi.injOn,?_⟩
    rintro _ ⟨v,hv,rfl⟩ y
    have h : F.Linked x p v := hv
    have t := eqv v.pos⁻¹ (x,y) v
    rw [show v.pos⁻¹ • v = V.mk 1 v.layer from
      congrArg (fun g => V.mk g v.layer) (inv_mul_cancel v.pos)] at t
    exact (same _ _ _ (h.lift y)).symm.trans t.symm
  · have eq : ∑ l, a (V.mk 1 l) * (F.lift Y).rank (V.mk 1 l) = k • ∑ l, b l := by
      ext z
      rw [sum_apply,smul_apply,sum_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_apply,zsmul_eq_mul,mul_comm]
      exact congrArg (fun n => n * b l z) (ht z.1 (V.mk 1 l)).2
    rwa [← eq]

variable [CompactSpace X] [CompactSpace Y] [Nonempty Y]

/-- Proposition 8 given the conclusion of Lemma 7 for the lifted family. -/
theorem choice_of_descent (ht : F.TypeK k) (μ : Charge Γ X ℤ) (mix : Mixing Γ Y)
    (hy : period Γ Y = 0) (hd : (F.lift Y).Descends)
    (hm : m • (1 : C(F.Whole × Y,ℤ)) ∈ differences Γ _) : k ∣ m :=
  Forest.dvd_of_descent mix μ hy (descended_of_choice ht hd hm)

end Paper5.Grove.Family
