import Paper9.WorldBox
import Mathlib.Topology.Perfect
import Mathlib.Dynamics.Minimal

/-! The full shift has no isolated points. Finite changes alone meet
every nonempty open cylinder. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase
variable {G K : Type} [Group G] [Group K] [TopologicalSpace K]

omit [Group K] in
theorem perfect [Nontrivial K] : PerfectSpace (Space G K) := by
  refine ⟨preperfect_iff_nhds.mpr ?_⟩
  intro x _ U h
  obtain ⟨W,w,o,m⟩ := mem_nhds_iff.mp h
  obtain ⟨F,u,hf,s⟩ := isOpen_pi_iff.mp o x m
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset F
  obtain ⟨v,hv⟩ := exists_ne (x k)
  refine ⟨Function.update x k v,⟨w (s ?_),mem_univ _⟩,?_⟩
  · intro i hi
    rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))]
    exact (hf i hi).2
  intro eq
  exact hv (by simpa using congrFun eq k)

theorem hit (x : Space G K) {U : Set (Space G K)} (o : IsOpen U) (ne : U.Nonempty) :
    ∃ a : Lamp G K, a.move = 1 ∧ a • x ∈ U := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨F,u,hf,s⟩ := isOpen_pi_iff.mp o y hy
  let a := Lamp.box F (1,fun i => y i.val * (x i.val)⁻¹)
  refine ⟨a,rfl,s ?_⟩
  intro i hi
  have eq : (a • x) i = y i := by
    simp [Lamp.act,a,Lamp.box,show i ∈ F from hi]
  rw [eq]
  exact (hf i hi).2

theorem minimal : MulAction.IsMinimal (Lamp G K) (Space G K) := by
  refine ⟨fun x => dense_iff_inter_open.mpr ?_⟩
  intro U o ne
  obtain ⟨a,_,h⟩ := hit x o ne
  exact ⟨a • x,h,⟨a,rfl⟩⟩

end Paper9.UniversalCase
