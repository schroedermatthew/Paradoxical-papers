import Paper9.OrbitGProjection

/-! Lifting (21) through finite normal subgroup orbits. The
fiber cardinal is constant over each class of the quotient tower. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG
open Tower

variable {G X Q Y : Type} [Group G] [Group Q] [MetricSpace X] [MetricSpace Y]
  [MulAction G X] [MulAction Q Y] {D N : Subgroup G} {R : Y → Y → Prop}


def TowerApprox (Q Y : Type) [Group Q] [MetricSpace Y] [MulAction Q Y] : Prop :=
  ∀ K : Finset Q, ∀ n : ℕ, 0 < n → ∃ F : Y → Y → Prop, GTower Q F ∧ Uniform F K n

namespace Projection

variable (P : Projection D N X Q Y)

def fib (y : Y) := {x | P.π x = y}

theorem fin (hn : (N : Set G).Finite) (x) : (P.fib (P.π x)).Finite := by
  apply (hn.image (fun g => g • x)).subset
  intro y h
  exact (P.fiber _ _).mp (Eq.symm h)

theorem image {x y} (r : R (P.π x) y) (h : GTower Q R) :
    ∃ g : G, P.fib y = (fun z => g • z) '' P.fib (P.π x) := by
  obtain ⟨a,e,_⟩ := h.local_move r
  obtain ⟨g,hg,rfl⟩ := P.onto a
  refine ⟨g,Set.ext fun z => ?_⟩
  constructor
  · intro hz
    refine ⟨g⁻¹ • z,?_,smul_inv_smul _ _⟩
    apply MulAction.injective (P.q g)
    change P.q g • P.π (g⁻¹ • z) = P.q g • P.π x
    rw [← P.action _ hg,smul_inv_smul,e]
    exact hz
  · rintro ⟨w,hw,rfl⟩
    change P.π (g • w) = y
    exact (P.action _ hg w).trans ((congrArg (fun z => P.q g • z) hw).trans e)

theorem number (hn : (N : Set G).Finite) (h : GTower Q R) {x} {U : Set Y}
    (fu : U.Finite) (sub : ∀ y ∈ U, R (P.π x) y) :
    (P.π ⁻¹' U).ncard = U.ncard * (P.fib (P.π x)).ncard := by
  have fin' (y) (hy : y ∈ U) : (P.fib y).Finite := by
    obtain ⟨g,eg⟩ := P.image (sub y hy) h
    rw [eg]; exact (P.fin hn x).image _
  have dis : U.PairwiseDisjoint P.fib := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ ha hb => ne ((Eq.symm ha).trans hb)
  have eq : P.π ⁻¹' U = ⋃ y ∈ U, P.fib y := by
    ext z
    exact ⟨fun hz => mem_iUnion₂.mpr ⟨_,hz,rfl⟩,fun hz => by
      obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp hz
      change P.π z ∈ U; rw [show P.π z = y from h]; exact hy⟩
  rw [eq,fu.ncard_biUnion fin' dis,finsum_mem_eq_finite_toFinset_sum _ fu]
  calc
    _ = ∑ _y ∈ fu.toFinset, (P.fib (P.π x)).ncard := by
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨g,e⟩ := P.image (sub y (fu.mem_toFinset.mp hy)) h
      rw [e,ncard_image_of_injective _ (MulAction.injective g)]
    _ = _ := by simp [ncard_eq_toFinset_card U fu]

variable [CompactSpace Y] [ContinuousConstSMul Q Y]

theorem uniform (hn : (N : Set G).Finite) (h : GTower Q R)
    {I : Finset G} (hi : ∀ g ∈ I, g ∈ D) {n : ℕ} [DecidableEq Q]
    (u : Uniform R (I.image P.q) n) :
    Uniform (P.lift R) I n := by
  intro x g hg
  let S := {z | R (P.π x) z}
  have fs : S.Finite := by
    obtain ⟨J,hJ⟩ := uniform_moves h
    exact (J.finite_toSet.image (fun q => q • P.π x)).subset fun z a => hJ _ _ a
  have fb : (bad S (P.q g)).Finite := fs.subset fun _ hy => hy.1
  have eq : bad {z | P.lift R x z} g = P.π ⁻¹' (bad S (P.q g)) := by
    ext z; simp [lift,bad,S,P.action _ (hi _ hg)]
  change n * (bad {z | P.lift R x z} g).ncard ≤ (P.π ⁻¹' S).ncard
  rw [eq,P.number hn h (x := x) fb (fun _ hy => hy.1),
    P.number hn h (x := x) fs (fun _ hy => hy),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (u _ _ (Finset.mem_image_of_mem _ hg))

include P in
theorem approx (hn : (N : Set G).Finite) (le : N ≤ D) (h : TowerApprox Q Y) : Approx X D N := by
  classical
  intro I hi n pos
  obtain ⟨F,t,u⟩ := h (I.image P.q) n pos
  exact ⟨_,P.control hn le t,P.covers t.tower.equiv,P.uniform hn t hi u⟩

end Projection
end Paper9.OrbitG
