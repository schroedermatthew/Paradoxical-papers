import Paper7.SparseDelete
import Paper7.SparseOpen
import Paper7.SparseHall
import Paper7.SparseLimit

/-! # Paper 7, §13.3. Matching by continuous swaps

At stage n we meet a basic open set by matching a nonempty clopen patch
to its image. The reserve controls large sets, and a finite test copied
from one matched pair controls small sets.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W) [Fintype I]

open TopologicalSpace
variable [Nonempty I] [T2Space W] [ZeroDimensionalSpace W]

/-- Visit one open set while keeping Hall's inequalities on the remainder. -/
theorem visit (n : ℕ) (U : Set W) (cl : IsClopen U) (h : C.Reserve n U)
    (O : Set W) (op : IsOpen O) :
    ∃ (i : I) (D : Set W), IsClopen D ∧ D ⊆ U ∧
      (∀ x ∈ D, C.τ i x ∈ D ∧ C.τ i x ≠ x) ∧
      C.Reserve (n+1) (U \ D) ∧ (O.Nonempty → ∃ x ∈ O, x ∉ U \ D) := by
  by_cases ne : (O ∩ U).Nonempty
  · let k := 2 * scale n + 2
    obtain ⟨S,sub,cs,⟨x,hx⟩,same,sep⟩ :=
      C.patch cl (op.inter cl.isOpen) ne (k+1) (4 * scale n + 6)
    obtain ⟨i,mv,active,H⟩ := C.mate h.1 (sub hx).2
    have live (z : W) (hz : z ∈ S) : C.τ i z ≠ z ∧ C.τ i z ∈ U := by
      have s := same x hx z hz
      exact ⟨fun eq => mv ((s.1 [i] [] (by simp) (by simp)).mpr eq),
        (s.2 [i] (by simp)).mp active⟩
    have ci : IsClopen ((C.τ i) '' S) :=
      ⟨(C.τ i).isClosedMap _ cs.isClosed,(C.τ i).isOpenMap _ cs.isOpen⟩
    refine ⟨i,S ∪ (C.τ i) '' S,cs.union ci,?_,?_,C.delete_patch h i sep
      (fun z hz => C.local_of_same (same x hx z hz) i H),
      fun _ => ⟨x,(sub hx).1,fun e => e.2 (.inl hx)⟩⟩
    · rintro z (hz|⟨y,hy,rfl⟩)
      · exact (sub hz).2
      · exact (live _ hy).2
    · rintro z (hz|⟨y,hy,rfl⟩)
      · exact ⟨.inr ⟨z,hz,rfl⟩,(live _ hz).1⟩
      · rw [C.inv]
        exact ⟨.inl hy,(live _ hy).1.symm⟩
  · let i := Classical.arbitrary I
    have e := C.delete_patch (S := ∅) h i (by simp) (by simp)
    refine ⟨i,∅,isClopen_empty,Set.empty_subset _,by simp,by simpa using e,?_⟩
    rintro ⟨x,hx⟩
    exact ⟨x,hx,fun hx' => ne ⟨x,hx,hx'.1⟩⟩

/-- Case of the category matching theorem needed for the tagged actions. -/
theorem full_of_expansion [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (expand : ∀ A : Finset W, 2*A.card ≤ (C.N Set.univ A).card) : C.Full :=
  C.limit C.Reserve (C.reserve_zero expand) C.visit

end Paper7.Sparse.Chart
