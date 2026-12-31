import Mathlib.Data.Set.Finite.List
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Separation.Hausdorff
import Paper7.SparseSame

/-! # Paper 7 §13.3. A separated clopen set of centers

A word equality is closed and need not be open. Shrinking a nonempty
open set finitely many times suffices to make all such tests uniform
on some smaller nonempty open set. Apply the same method to ensure that
no short word can move between two distinct centers.
-/

open Classical Set
namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W)

theorem continuous_run (w : List I) : Continuous (C.run w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (C.τ i).continuous.comp ih

/-- Pairwise conditions on the selected open set persist under shrinking. -/
private theorem finitely {A : Type} (p : A → W → W → Prop)
    (one : ∀ a (V : Set W), IsOpen V → V.Nonempty →
      ∃ S ⊆ V, IsOpen S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ z ∈ S, p a x z)
    (s : Finset A) {O : Set W} (op : IsOpen O) (ne : O.Nonempty) :
    ∃ S ⊆ O, IsOpen S ∧ S.Nonempty ∧ ∀ a ∈ s, ∀ x ∈ S, ∀ z ∈ S, p a x z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨O,Subset.rfl,op,ne,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨V,hv,ov,nv,prev⟩ := ih
    obtain ⟨S,hs,os,ns,last⟩ := one a V ov nv
    refine ⟨S,hs.trans hv,os,ns,?_⟩
    intro b hb x hx z hz
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact last x hx z hz
    · exact prev b h x (hs hx) z (hs hz)

private theorem closed_test (p : W → Prop) (hp : IsClosed {x | p x})
    (V : Set W) (op : IsOpen V) (ne : V.Nonempty) :
    ∃ S ⊆ V, IsOpen S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ z ∈ S, (p x ↔ p z) := by
  by_cases h : ∀ x ∈ V, p x
  · exact ⟨V,Subset.rfl,op,ne,fun x hx z hz => iff_of_true (h x hx) (h z hz)⟩
  push Not at h
  obtain ⟨x,hx,e⟩ := h
  exact ⟨V ∩ {x | p x}ᶜ,inter_subset_left,op.inter hp.isOpen_compl,⟨x,hx,e⟩,
    fun _ ha _ hb => iff_of_false ha.2 hb.2⟩

variable [T2Space W]

private theorem displace (f : W → W) (hf : Continuous f)
    (V : Set W) (op : IsOpen V) (ne : V.Nonempty) :
    ∃ S ⊆ V, IsOpen S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ z ∈ S, f x = z → x = z := by
  by_cases h : ∀ x ∈ V, x = f x
  · exact ⟨V,Subset.rfl,op,ne,fun x hx _ _ e => (h x hx).trans e⟩
  push Not at h
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨A,B,oa,ob,ha,hb,d⟩ := t2_separation e
  refine ⟨V ∩ (A ∩ f ⁻¹' B),inter_subset_left,op.inter (oa.inter (ob.preimage hf)),
    ⟨x,hx,ha,hb⟩,?_⟩
  rintro y hy _ hz rfl
  exact (disjoint_left.mp d hz.2.1 hy.2.2).elim

theorem patch [Fintype I] [ZeroDimensionalSpace W]
    {U O : Set W} (cl : IsClopen U) (op : IsOpen O) (ne : O.Nonempty) (k R : ℕ) :
    ∃ S ⊆ O, IsClopen S ∧ S.Nonempty ∧
      (∀ x ∈ S, ∀ z ∈ S, C.Same U k x z) ∧
      (∀ x ∈ S, ∀ z ∈ S, C.Dist x z R → x = z) := by
  let words (m : ℕ) := (List.finite_length_le I m).toFinset
  have mem {w : List I} {m : ℕ} (h : w.length ≤ m) : w ∈ words m :=
    (List.finite_length_le I m).mem_toFinset.mpr h
  obtain ⟨V,hv,ov,nv,eq⟩ := finitely
    (fun (a : List I × List I) x z =>
      (C.run a.1 x = C.run a.2 x ↔ C.run a.1 z = C.run a.2 z))
    (fun a => closed_test _ (isClosed_eq (C.continuous_run a.1) (C.continuous_run a.2)))
    (words k ×ˢ words k) op ne
  obtain ⟨A,ha,oa,na,reg⟩ := finitely
    (fun w x z => (C.run w x ∈ U ↔ C.run w z ∈ U))
    (fun w => closed_test _ (cl.isClosed.preimage (C.continuous_run w)))
    (words k) ov nv
  obtain ⟨B,hb,ob,⟨b,bin⟩,sep⟩ := finitely (fun w x z => C.run w x = z → x = z)
    (fun w => displace _ (C.continuous_run w)) (words R) oa na
  obtain ⟨S,cs,bs,hs⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open bin ob
  have sa := hs.trans hb
  have sv := sa.trans ha
  refine ⟨S,sv.trans hv,cs,⟨b,bs⟩,?_,?_⟩
  · intro x hx z hz
    exact ⟨fun u v hu h => eq (u,v) (Finset.mem_product.mpr ⟨mem hu,mem h⟩)
      x (sv hx) z (sv hz),fun u hu => reg u (mem hu) x (sa hx) z (sa hz)⟩
  · rintro x hx z hz ⟨w,hw,e⟩
    exact sep w (mem hw) x (hs hx) z (hs hz) e

end Paper7.Sparse.Chart
