import Paper9.OrbitGApprox
import Mathlib.Dynamics.Minimal

/-! The union is AF by Proposition 8, and dense by an elementary
finite-cover argument using (23). No weak-limit argument is needed. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D N : Subgroup G} {R F : X → X → Prop}

namespace Plan
variable {p : Chain G} (A : Plan X p)

def union (x y : X) := ∃ i, A.T i x y

theorem sub : A.union ≤ Embed.Orbit G := by
  rintro x y ⟨i,r⟩
  obtain ⟨g,_,h,_⟩ := (A.controlled i).loc _ _ r
  exact ⟨g,h⟩

theorem mono {i j} (h : i ≤ j) : A.T i ≤ A.T j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (A.inc _)

theorem eqv : Equivalence A.union := by
  refine ⟨fun x => ⟨0,(A.controlled 0).eqv.refl x⟩,?_,?_⟩
  · rintro x y ⟨n,h⟩; exact ⟨n,(A.controlled n).eqv.symm h⟩
  · rintro x y z ⟨i,h⟩ ⟨j,g⟩
    exact ⟨max i j,(A.controlled _).eqv.trans (A.mono (le_max_left _ _) _ _ h)
      (A.mono (le_max_right _ _) _ _ g)⟩

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
  [ContinuousConstSMul G X]

theorem af : IsAF A.union :=
  Germ.proposition8 (fun n => (A.controlled n).tame) A.inc

omit [SecondCountableTopology X] in
theorem dense (hm : MulAction.IsMinimal G X) (x : X) : Dense {y | A.union x y} := by
  classical
  rw [dense_iff_inter_open]
  intro U o ne
  let V (g : G) := (fun z => g • z) ⁻¹' U
  obtain ⟨K,hk⟩ := isCompact_univ.elim_finite_subcover V
    (fun g => o.preimage (continuous_const_smul _))
    (show univ ⊆ ⋃ g, V g from (o.iUnion_preimage_smul G ne).symm.subset)
  obtain ⟨n,lt,_,u⟩ := A.approx K (K.card+1)
  let S := {z | A.T n x z}
  have fin : S.Finite := (A.controlled n).tame.fin x
  have pos : 0 < S.ncard := (ncard_pos fin).mpr ⟨x,(A.controlled n).eqv.refl x⟩
  by_contra bad'
  have sub : S ⊆ ⋃ g ∈ K, bad S g := by
    intro z hz
    obtain ⟨g,hg,h⟩ := mem_iUnion₂.mp (hk (mem_univ z))
    exact mem_iUnion₂.mpr ⟨g,hg,hz,fun k => bad' ⟨_,h,n,k⟩⟩
  have fs : (⋃ g ∈ K, bad S g).Finite := fin.subset fun z hz => by
    obtain ⟨_,_,e⟩ := mem_iUnion₂.mp hz; exact e.1
  apply (Nat.mul_lt_mul_of_pos_right (show K.card < n from lt) pos).not_ge
  calc
    n * S.ncard ≤ n * ∑ g ∈ K, (bad S g).ncard :=
      Nat.mul_le_mul_left _ ((ncard_le_ncard sub fs).trans (K.set_ncard_biUnion_le _))
    _ = ∑ g ∈ K, n * (bad S g).ncard := Finset.mul_sum _ _ _
    _ ≤ ∑ _g ∈ K, S.ncard := Finset.sum_le_sum (u x)
    _ = _ := by simp

end Plan
end Paper9.OrbitG
