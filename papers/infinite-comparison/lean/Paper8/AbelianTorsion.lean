import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Abel

/-! §§6.1, 6.4. Finitely many torsion errors with finite orbits
generate a finite invariant subgroup. Thickening a set by this
subgroup absorbs all errors at once. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Abelian
variable {A ι : Type} [AddCommGroup A]

def FiniteTorsionOrbits (α : ι → AddAut A) : Prop :=
  ∀ x : A, IsOfFinAddOrder x →
    (Set.range fun g : AddSubgroup.closure (Set.range α) => g.val x).Finite

/-- Close all relevant orbits under the additive group operations. -/
theorem invariant {α : ι → AddAut A} (ht : FiniteTorsionOrbits α)
    (E : Finset A) (he : ∀ x ∈ E, IsOfFinAddOrder x) :
    ∃ T : AddSubgroup A, (T : Set A).Finite ∧ (∀ x ∈ E, x ∈ T) ∧
      ∀ i, ∀ x ∈ T, α i x ∈ T := by
  let H := AddSubgroup.closure (Set.range α)
  let Y := ⋃ x ∈ (E : Set A), Set.range fun g : H => g.val x
  have fy : Y.Finite := E.finite_toSet.biUnion fun x hx => ht x (he x hx)
  let T := AddSubgroup.closure Y
  have tor : T ≤ AddCommGroup.torsion A := by
    apply (AddSubgroup.closure_le _).mpr
    intro t hy
    obtain ⟨x,hx,g,rfl⟩ := Set.mem_iUnion₂.mp hy
    apply (AddCommGroup.mem_torsion _).mpr
    obtain ⟨n,hp,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (he x hx)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n,hp,by rw [← map_nsmul,hn,map_zero]⟩
  have ttor : IsAddTorsion T := fun t =>
    (T.subtype_injective.isOfFinAddOrder_iff).mp
      ((AddCommGroup.mem_torsion _).mp (tor t.property))
  let : IsAddFG T := AddSubgroup.isAddFG_iff_finite.mpr ⟨Y,fy,rfl⟩
  refine ⟨T,Set.finite_coe_iff.mp (AddCommGroup.finite_of_fg_isAddTorsion T ttor),?_,?_⟩
  · exact fun x hx => AddSubgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨x,hx,(0 : H),rfl⟩)
  intro i
  let a : H := ⟨α i,AddSubgroup.subset_closure (Set.mem_range_self i)⟩
  change T ≤ T.comap (α i).toAddMonoidHom
  apply (AddSubgroup.closure_le _).mpr
  intro t hy
  obtain ⟨x,hx,g,rfl⟩ := Set.mem_iUnion₂.mp hy
  exact AddSubgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨x,hx,a + g,rfl⟩)

variable [Fintype ι] {α : ι → AddAut A} {Z V : Finset A}

omit [Fintype ι] in
private theorem thickening (T : AddSubgroup A) (hT : (T : Set A).Finite)
    (inv : ∀ i, ∀ x ∈ T, α i x ∈ T) (i : ι) (R : Finset A)
    (cover : ∀ x ∈ Z - V + V.image (α i), ∃ r ∈ R, ∃ v ∈ V, x - r - v ∈ T) :
    let B := V + hT.toFinset
    Z - B + B.image (α i) ⊆ R + B := by
  intro B y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
  obtain ⟨z,hz,c,hc,rfl⟩ := mem_sub.mp ha
  obtain ⟨v,hv,p,hp,rfl⟩ := mem_add.mp hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,q,hq,rfl⟩ := mem_add.mp hw
  obtain ⟨r,hr,t,hv',herr⟩ := cover (z - v + α i u)
    (mem_add.mpr ⟨_,mem_sub.mpr ⟨_,hz,_,hv,rfl⟩,_,mem_image_of_mem _ hu,rfl⟩)
  have far := T.add_mem (T.sub_mem herr (hT.mem_toFinset.mp hp))
    (inv i _ (hT.mem_toFinset.mp hq))
  exact mem_add.mpr ⟨_,hr,_,mem_add.mpr ⟨_,hv',_,hT.mem_toFinset.mpr far,rfl⟩,
    by rw [map_add]; abel⟩

/-- If a uniformly bounded number of translates covers each projected
sumset, thickening the chosen lifts gives the same bound upstairs. -/
theorem absorb (ht : FiniteTorsionOrbits α) (hv : V.Nonempty) (sym : -V = V)
    (J : ℕ) (cover : ∀ i, ∃ R : Finset A, R.card ≤ J ∧
      ∀ x ∈ Z - V + V.image (α i), ∃ r ∈ R, ∃ v ∈ V, IsOfFinAddOrder (x-r-v)) :
    ∃ B : Finset A, B.Nonempty ∧ -B = B ∧
      ∀ i, (Z - B + B.image (α i)).card ≤ J * B.card := by
  choose R hr hc using cover
  let S := univ.biUnion fun i => Z - V + V.image (α i) - R i - V
  let E := S.filter IsOfFinAddOrder
  obtain ⟨T,hT,mem,inv⟩ := invariant ht E (fun _ h => (mem_filter.mp h).2)
  let B := V + hT.toFinset
  refine ⟨B,?_,?_,fun i => ?_⟩
  · obtain ⟨v,h⟩ := hv
    exact ⟨_,mem_add.mpr ⟨_,h,_,hT.mem_toFinset.mpr T.zero_mem,rfl⟩⟩
  · have hneg : -hT.toFinset = hT.toFinset := by
      ext a
      simp
    rw [show B = V + hT.toFinset from rfl,neg_add,sym,hneg]
  · refine (card_le_card (thickening T hT inv i (R i) ?_)).trans
      (card_add_le.trans (Nat.mul_le_mul_right _ (hr i)))
    intro x hx
    obtain ⟨r,hm,v,hv',he⟩ := hc i x hx
    refine ⟨r,hm,v,hv',mem _ (mem_filter.mpr ⟨?_,he⟩)⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sub.mpr
      ⟨_,mem_sub.mpr ⟨_,hx,_,hm,rfl⟩,_,hv',rfl⟩⟩

end Paper8.Abelian
