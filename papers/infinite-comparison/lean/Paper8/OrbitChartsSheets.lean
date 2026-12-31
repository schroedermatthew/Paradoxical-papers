import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! §7.2. An open map with constant finite fiber cardinality admits
local continuous enumerations. The neighborhoods separating the
points of one fiber may be prescribed in advance. -/

open Finset
open scoped Classical
namespace Paper8

namespace OrbitCharts

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ρ : X → Y} {b : ℕ}

/-- The value over each nearby point is characterized uniquely by
the sheet in which it lies. This also proves continuity of each branch. -/
theorem sheets (ho : IsOpenMap ρ) (fib : Y → Finset X)
    (mem : ∀ y x, x ∈ fib y ↔ ρ x = y) (card : ∀ y, (fib y).card = b)
    (y : Y) (U : X → Set X) (hu : ∀ x, x ∈ U x ∧ IsOpen (U x))
    (sep : (fib y : Set X).PairwiseDisjoint U) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∃ e : ∀ z : V, ↥(fib y) ≃ ↥(fib z.val),
        (∀ i, Continuous (fun z : V => (e z i).val)) ∧
        (∀ z i, (e z i).val ∈ U i.val) ∧
        ∀ z i x, x ∈ U i.val → ρ x = z.val → (e z i).val = x := by
  let V := ⋂ i : fib y, ρ '' U i.val
  have hv : IsOpen V := isOpen_iInter_of_finite (fun i => ho _ (hu i.val).2)
  have hy : y ∈ V := Set.mem_iInter.mpr fun i =>
    ⟨i.val,(hu i.val).1,(mem y _).mp i.property⟩
  have ex (z : V) (i : fib y) : ∃ x : fib z.val, x.val ∈ U i.val := by
    obtain ⟨x,hx,h⟩ := Set.mem_iInter.mp z.property i
    exact ⟨⟨x,(mem _ _).mpr h⟩,hx⟩
  choose s hs using ex
  have bij (z : V) : Function.Bijective (s z) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_coe,Fintype.card_coe,card,card]⟩
    intro i j he
    by_contra ne
    have hd := sep i.property j.property (fun eq => ne (Subtype.ext eq))
    exact Set.disjoint_left.mp hd (hs z i) (by rw [he]; exact hs z j)
  let e (z : V) := Equiv.ofBijective _ (bij z)
  have uniq (z : V) (i : fib y) (x : X) (hx : x ∈ U i.val) (eq : ρ x = z.val) :
      (e z i).val = x := by
    obtain ⟨j,hj⟩ := (e z).surjective ⟨x,(mem _ _).mpr eq⟩
    have h' : (e z j).val = x := congrArg Subtype.val hj
    have same : i = j := by
      by_contra ne
      have hd := sep i.property j.property (fun t => ne (Subtype.ext t))
      exact Set.disjoint_left.mp hd hx (h' ▸ (show (e z j).val ∈ U j.val from hs z j))
    rwa [same]
  refine ⟨V,hv,hy,e,?_,hs,uniq⟩
  intro i
  apply continuous_def.mpr
  intro T ht
  have he : (fun z : V => (e z i).val) ⁻¹' T =
      Subtype.val ⁻¹' (ρ '' (U i.val ∩ T)) := by
    ext z
    constructor
    · intro h
      exact ⟨_,⟨hs z i,h⟩,(mem _ _).mp (e z i).property⟩
    · rintro ⟨x,⟨hx,h⟩,eq⟩
      change (e z i).val ∈ T
      rwa [uniq z i x hx eq]
  rw [he]
  exact (ho _ ((hu i.val).2.inter ht)).preimage continuous_subtypeVal

end OrbitCharts
end Paper8
