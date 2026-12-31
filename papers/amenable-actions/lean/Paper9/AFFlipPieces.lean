import Paper9.AFFlipChanges
import Mathlib.Order.Disjointed
import Mathlib.Topology.Connected.TotallyDisconnected

/-! On a disjoint clopen decomposition of the dense open complement,
the added generator flips precisely the coordinate indexing the piece. -/

open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.AFFlip

theorem pieces {U : Set A} (o : IsOpen U) (d : Dense U) :
    ∃ V : ℕ → Set A, (∀ i, IsClopen (V i)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      (⋃ i, V i) = U := by
  obtain ⟨B,h,c,b⟩ := (isTopologicalBasis_isClopen (X := A)).exists_countable
  let S := {V ∈ B | V ⊆ U}
  have cov (a : A) (m : a ∈ U) : ∃ V ∈ S, a ∈ V := by
    obtain ⟨V,i,j,k⟩ := b.exists_subset_of_mem_open m o
    exact ⟨V,⟨i,k⟩,j⟩
  obtain ⟨x,hx⟩ := d.nonempty
  obtain ⟨W,m,_⟩ := cov _ hx
  obtain ⟨f,e⟩ := (c.mono (show S ⊆ B from fun _ k => k.1)).exists_eq_range ⟨W,m⟩
  have mem (i : ℕ) : f i ∈ S := e.symm ▸ mem_range_self i
  have cl (i : ℕ) : IsClopen (f i) := h (mem i).1
  refine ⟨disjointed f,fun i => disjointedRec (p := IsClopen) (f := f)
    (fun _ j l => l.inter (cl j).compl) (cl i),disjoint_disjointed f,?_⟩
  rw [iUnion_disjointed]
  apply Subset.antisymm (iUnion_subset fun i => (mem i).2)
  intro a ha
  obtain ⟨V,m,i⟩ := cov a ha
  obtain ⟨n,rfl⟩ := e ▸ m
  exact mem_iUnion.mpr ⟨n,i⟩

def toggle : K := Multiplicative.ofAdd 1

theorem toggle_ne : toggle ≠ 1 := by decide

variable (V : ℕ → Set A)

def mask (a : A) (i : ℕ) := if a ∈ V i then toggle else 1

theorem mask_eq (a : A) : mask V a = 1 ↔ a ∉ ⋃ i, V i := by
  constructor
  · intro h e
    obtain ⟨i,m⟩ := mem_iUnion.mp e
    exact toggle_ne ((ite_eq_left m).symm.trans (congrFun h i))
  intro h
  exact funext fun i => ite_eq_right (show a ∉ V i from fun m => h (mem_iUnion.mpr ⟨i,m⟩))

theorem thin_mask (dis : Pairwise (Function.onFun Disjoint V)) (a : A) : Thin (mask V a) := by
  apply Set.Subsingleton.finite
  intro i hi j hj
  have m : a ∈ V i := by_contra fun n => hi (ite_eq_right n)
  have k : a ∈ V j := by_contra fun n => hj (ite_eq_right n)
  by_contra ne
  exact disjoint_left.mp (dis ne) m k

theorem continuous_mask (cl : ∀ i, IsClopen (V i)) : Continuous (mask V) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases h : a ∈ V i
  · apply (continuousAt_const (y := toggle)).congr_of_eventuallyEq
    filter_upwards [(cl i).2.mem_nhds h] with y hy using ite_eq_left hy
  apply (continuousAt_const (y := (1 : K))).congr_of_eventuallyEq
  filter_upwards [(cl i).1.isOpen_compl.mem_nhds h] with y hy using ite_eq_right hy

def flip (cl : ∀ i, IsClopen (V i)) (dis : Pairwise (Function.onFun Disjoint V)) : Skew :=
  ⟨1,mask V,thin_one,thin_mask V dis,continuous_mask V cl⟩

theorem fixed (cl : ∀ i, IsClopen (V i)) (dis : Pairwise (Function.onFun Disjoint V)) :
    {x : X | flip V cl dis • x = x} = Prod.fst ⁻¹' (⋃ i, V i)ᶜ := by
  ext ⟨a,b⟩
  change (1*a,mask V a*b) = (a,b) ↔ a ∉ ⋃ i, V i
  rw [one_mul,Prod.mk.injEq,eq_self_iff_true,true_and,← mask_eq]
  exact ⟨fun e => mul_right_cancel (e.trans (one_mul _).symm),fun e => by rw [e,one_mul]⟩

end Paper9.AFFlip
