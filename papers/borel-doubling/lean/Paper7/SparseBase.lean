import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.GDelta.Basic

/-! # Paper 7, §13.3. Finite families of adjacency swaps

A label acts by a continuous involution. Fixed points are excluded
from its edges. A bit records the two sides of the bipartite graph.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Sparse

structure Chart (I W : Type) [TopologicalSpace W] where
  τ : I → W ≃ₜ W
  inv : ∀ i x, τ i (τ i x) = x
  side : W → Bool
  flip : ∀ i x, τ i x ≠ x → side (τ i x) ≠ side x

namespace Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W)

def edge (x y : W) := x ≠ y ∧ ∃ i, C.τ i x = y

theorem edge_symm {x y : W} (h : C.edge x y) : C.edge y x := by
  obtain ⟨ne,i,rfl⟩ := h
  exact ⟨ne.symm,i,C.inv i x⟩

def run (w : List I) (x : W) := w.foldr (fun i => C.τ i) x
def Dist (x y : W) (k : ℕ) := ∃ w : List I, w.length ≤ k ∧ C.run w x = y

theorem dist_refl (x : W) : C.Dist x x 0 := ⟨[],le_rfl,rfl⟩
theorem dist_step (i : I) (x : W) : C.Dist x (C.τ i x) 1 := ⟨[i],le_rfl,rfl⟩

variable {x y z : W} {k l : ℕ}
theorem dist_mono (h : C.Dist x y k) (le : k ≤ l) : C.Dist x y l := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,hw.trans le,e⟩

theorem dist_trans (a : C.Dist x y k) (b : C.Dist y z l) : C.Dist x z (k+l) := by
  obtain ⟨w,hw,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨v ++ w,by rw [List.length_append];omega,by rw [run,List.foldr_append];rfl⟩

theorem dist_symm (h : C.Dist x y k) : C.Dist y x k := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨w.reverse,by simpa using hw,?_⟩
  clear hw
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,run,List.foldr_append]
    change C.run w.reverse (C.τ i (C.τ i (C.run w x))) = x
    rw [C.inv,ih]

def Cluster (A : Finset W) := A.Nonempty ∧
  ∀ s : Finset W, s ⊆ A → s.Nonempty → s ≠ A →
    ∃ x ∈ s, ∃ y ∈ A, y ∉ s ∧ ∃ z, C.edge x z ∧ C.edge y z

def Full [MeasurableSpace W] : Prop :=
  ∃ R : Set (W × W), MeasurableSet R ∧
    (∀ x y, (x,y) ∈ R → C.edge x y) ∧
    (∀ x y, (x,y) ∈ R → (y,x) ∈ R) ∧
    (∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z) ∧
    IsMeagre {x | ¬ ∃ y, (x,y) ∈ R}

variable [Fintype I]

def N (U : Set W) (A : Finset W) : Finset W :=
  (A.biUnion fun a => Finset.univ.image fun i => C.τ i a).filter
    fun b => b ∈ U ∧ ∃ a ∈ A, C.edge a b

@[simp] theorem mem_N {U : Set W} {A : Finset W} :
    y ∈ C.N U A ↔ y ∈ U ∧ ∃ x ∈ A, C.edge x y := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨a,ha,_,i,e⟩ := h.2
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩⟩

def Hall (U : Set W) := ∀ A : Finset W, (∀ x ∈ A, x ∈ U) → A.card ≤ (C.N U A).card

end Chart
end Paper7.Sparse
