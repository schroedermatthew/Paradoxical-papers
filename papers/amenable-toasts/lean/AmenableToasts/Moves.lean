import FOne.Base
import Mathlib.Logic.Relation

/-! # Borel relations with bounded displacement

For a finite set `S` of group elements, `Adj S x y` means that some element of `S` takes `x` to `y`.
-/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves)
open Relation (Comp)

variable {G X : Type*} [Group G] [MulAction G X] {S T : Finset G} {x y z : X}

theorem adj_self (h : 1 ∈ S) (x : X) : Adj S x x := ⟨1,h,one_smul _ _⟩

theorem adj_mono (h : S ⊆ T) (k : Adj S x y) : Adj T x y := by
  obtain ⟨g,hg,e⟩ := k
  exact ⟨g,h hg,e⟩

theorem adj_trans (h : Adj S x y) (k : Adj T y z) : Adj (T*S) x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨t*g,Finset.mul_mem_mul ht hg,mul_smul t g x⟩

theorem adj_symm (hS : SymmMoves S) (h : Adj S x y) : Adj S y x := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,hS.2 g hg,inv_smul_smul g x⟩

/-- Factors that contain `1` only enlarge a product. -/
theorem sub_mul_left (h : 1 ∈ T) : S ⊆ T*S := fun g hg =>
  Finset.mem_mul.mpr ⟨1,h,g,hg,one_mul g⟩

theorem sub_mul_right (h : 1 ∈ T) : S ⊆ S*T := fun g hg =>
  Finset.mem_mul.mpr ⟨g,hg,1,h,mul_one g⟩

theorem one_mem_mul (h : 1 ∈ S) (k : 1 ∈ T) : 1 ∈ S*T := sub_mul_right k h

/-- **A family of cells.** This is a Borel relation that is symmetric and transitive. Its cells are
the classes of the points that are related to themselves. -/
structure Family [MeasurableSpace X] (K : X → X → Prop) : Prop where
  borel : MeasurableSet {p : X × X | K p.1 p.2}
  symm : ∀ x y, K x y → K y x
  trans : ∀ x y z, K x y → K y z → K x z

/-- A Borel relation that moves points only by elements of the finite set `D`. -/
structure Bounded [MeasurableSpace X] (D : Finset G) (R : X → X → Prop) : Prop where
  borel : MeasurableSet {p : X × X | R p.1 p.2}
  near : ∀ x y, R x y → Adj D x y

namespace Bounded
variable [MeasurableSpace X] {D E : Finset G} {P R : X → X → Prop}

theorem mono (h : Bounded D R) (k : D ⊆ E) : Bounded E R :=
  ⟨h.borel,fun x y r => adj_mono k (h.near x y r)⟩

theorem or (h : Bounded D P) (k : Bounded D R) : Bounded D (fun x y => P x y ∨ R x y) :=
  ⟨h.borel.union k.borel,fun x y => Or.rec (h.near x y) (k.near x y)⟩

/-- Each class is finite. -/
theorem finite (h : Bounded D R) (x : X) : {y | R x y}.Finite :=
  (D.finite_toSet.image fun g => g • x).subset fun y hy => h.near x y hy

/-- The intermediate point can be found with a group element. So the composition is Borel. -/
theorem comp [Countable G] (hm : ∀ g : G, Measurable fun x : X => g • x) (h : Bounded D P)
    (k : Bounded E R) : Bounded (E*D) (Comp P R) where
  borel := by
    have e : {p : X × X | Comp P R p.1 p.2} =
        ⋃ g : G, {p | P p.1 (g • p.1)} ∩ {p | R (g • p.1) p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · rintro ⟨z,a,b⟩
        obtain ⟨g,-,rfl⟩ := h.near _ _ a
        exact ⟨g,a,b⟩
      · rintro ⟨g,a,b⟩
        exact ⟨_,a,b⟩
    rw [e]
    exact MeasurableSet.iUnion fun g =>
      (h.borel.preimage (measurable_fst.prodMk ((hm g).comp measurable_fst))).inter
        (k.borel.preimage (((hm g).comp measurable_fst).prodMk measurable_snd))
  near := by
    rintro x y ⟨z,a,b⟩
    exact adj_trans (h.near x z a) (k.near z y b)

/-- The steps by elements of `D` themselves. -/
theorem adj [StandardBorelSpace X] (hm : ∀ g : G, Measurable fun x : X => g • x) (D : Finset G) :
    Bounded D (Adj D : X → X → Prop) where
  borel := by
    have e : {p : X × X | Adj D p.1 p.2} = ⋃ g ∈ D, {p : X × X | g • p.1 = p.2} := by
      ext p
      simp [Adj]
    rw [e]
    exact D.measurableSet_biUnion fun g _ =>
      measurableSet_eq_fun ((hm g).comp measurable_fst) measurable_snd
  near _ _ h := h

theorem eq [StandardBorelSpace X] : Bounded ({1} : Finset G) (Eq : X → X → Prop) where
  borel := measurableSet_eq_fun measurable_fst measurable_snd
  near _ _ h := ⟨1,Finset.mem_singleton_self 1,(one_smul G _).trans h⟩

end Bounded
end AmenableToasts
