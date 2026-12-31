import Paper9.OrbitGReduced
import Paper9.OrbitComponentDefs
import Mathlib.Topology.Baire.Lemmas

/-! The generic stabilizer decomposition in Theorem G(b).
The interiors of the level closures are the desired open components. -/

open Set Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G X : Type} [Group G] [Countable G] [MetricSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [Nonempty X]

def norm (H : Subgroup G) : Subgroup G where
  carrier := {g : G | MulAut.conj g • H = H}
  one_mem' := by simp
  mul_mem' := by
    intro g t hg ht
    change MulAut.conj g • H = H at hg
    change MulAut.conj t • H = H at ht
    change MulAut.conj (g*t) • H = H
    rw [map_mul,mul_smul,ht,hg]
  inv_mem' := by
    intro g h
    change MulAut.conj g • H = H at h
    change MulAut.conj g⁻¹ • H = H
    rw [map_inv]
    exact inv_smul_eq_iff.mpr h.symm

def branch (M H : Subgroup G) : Set X := interior (closure {x | slice M x = H})

omit [Countable G] [CompactSpace X] [Nonempty X] in
theorem branch_smaller {M H : Subgroup G} (le : H ≤ M) {x : X}
    (h : x ∈ branch M H) : H ≤ slice M x := by
  refine le_inf le ?_
  have sub : {z : X | slice M z = H} ⊆ fixedGroup H := by
    intro z hz
    change H ≤ MulAction.stabilizer G z
    rw [← show slice M z = H from hz]
    exact inf_le_right
  exact (fixed_closed H).closure_subset (closure_mono sub (interior_subset h))

omit [Countable G] [CompactSpace X] [Nonempty X] in
theorem branch_le {M H K : Subgroup G} (le : H ≤ M) {x : X}
    (h : x ∈ branch M H) (k : x ∈ branch M K) : H ≤ K := by
  have a : x ∈ closure {z | slice M z = K} := interior_subset k
  obtain ⟨z,hz,e⟩ := mem_closure_iff.mp a (branch M H) isOpen_interior h
  exact (branch_smaller le hz).trans (Eq.le e)

omit [Countable G] [CompactSpace X] [Nonempty X] in
theorem branch_move (M : Subgroup G) [M.Normal] (H : Subgroup G)
    (g : G) (x : X) (h : x ∈ branch M H) : g • x ∈ branch M (MulAut.conj g • H) := by
  let t : X ≃ₜ X := Homeomorph.smul g
  have eq : t ⁻¹' {z | slice M z = MulAut.conj g • H} = {z | slice M z = H} := by
    ext z
    change slice M (g • z) = MulAut.conj g • H ↔ _
    rw [slice_smul]
    exact (MulAction.injective (MulAut.conj g)).eq_iff
  change x ∈ t ⁻¹' branch M (MulAut.conj g • H)
  rw [branch,t.preimage_interior,t.preimage_closure,eq]
  exact h

theorem component_of_interior (hm : MulAction.IsMinimal G X)
    (M : Subgroup G) [M.Normal] (p : VirtuallyPolycyclic M) :
    ∃ (J : Subgroup G) (V : Set X) (_ : Component J V) (x₀ : V),
      ∀ m ∈ M, m • x₀.val = x₀.val → ∀ x ∈ V, m • x = x := by
  let S := range (slice M (X := X))
  have : Countable S := (slices M p).to_subtype
  let A (H : S) := {x : X | slice M x = H.val}
  have cov : ⋃ H : S, closure (A H) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨⟨_,mem_range_self x⟩,subset_closure (show slice M x = _ from rfl)⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) cov
  let H := i.val
  let V := branch M H (X := X)
  have op : IsOpen V := isOpen_interior
  obtain ⟨x₀,h₀,eq⟩ := mem_closure_iff.mp (interior_subset hx) V op hx
  have le : H ≤ M := (Eq.ge (show slice M x₀ = H from eq)).trans inf_le_left
  have ret (g : G) (y : X) (hy : y ∈ V) : g • y ∈ V ↔ g ∈ norm H := by
    have m := branch_move M H g y hy
    change g • y ∈ V ↔ MulAut.conj g • H = H
    constructor
    · intro h
      have e : MulAut.conj g • H ≤ M := by
        have l := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g) |>.mpr le
        rwa [Subgroup.Normal.conj_smul_eq_self g M] at l
      exact le_antisymm (branch_le e m h) (branch_le le h m)
    intro e
    rwa [e] at m
  have cl : IsClosed V := by
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨_,⟨g,rfl⟩,h⟩ := (hm.dense_orbit y).exists_mem_open op ⟨x₀,h₀⟩
    obtain ⟨z,hz,hv⟩ := mem_closure_iff.mp hy _ (op.preimage (continuous_const_smul g)) h
    have mem := (norm H).inv_mem ((ret g z hv).mp hz)
    simpa using (ret _ _ h).mpr mem
  refine ⟨_,V,⟨⟨cl,op⟩,⟨x₀,h₀⟩,ret⟩,⟨x₀,h₀⟩,?_⟩
  intro m hm' fix y hy
  have b : m ∈ H := by
    rw [← show slice M x₀ = H from eq]
    exact ⟨hm',fix⟩
  exact (branch_smaller le hy b).2

end Paper9.OrbitG
