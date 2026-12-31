import SparseErrors.Shift

/-! # §3.1. The alternative finite stages, with only the whole space listed -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Tiles

theorem uniform_step (e : ET2 G) (D T : Finset G) (n : ℕ) :
    ∃ L : Finset G, 1 ∈ L ∧ ∀ (Y : Type) [MulAction G Y] [MeasurableSpace Y]
      [StandardBorelSpace Y] [MeasurableConstSMul G Y], ∀ r : Approximation Y D,
        ∃ s : Approximation Y (D*L*D), (∀ x y, r.rel x y → s.rel x y) ∧
          ∃ m, BorelTransfer (L*D) (errors s.rel T) Set.univ (n+1) m := by
  let S := D*T*D ∪ (D*T*D)⁻¹
  have sym (g) (hg : g ∈ S) : g⁻¹ ∈ S := by
    rcases Finset.mem_union.mp hg with h|h
    · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨g,h,rfl⟩)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp h
    rw [inv_inv]
    exact Finset.mem_union_left _ ha
  obtain ⟨L,u,small⟩ := e S sym ((n+1)*D.card+1) (Nat.succ_pos _)
  refine ⟨L,u.one,?_⟩
  intro Y _ _ _ _ r
  obtain ⟨f,mf,inj,eq⟩ := coding (G := G) (X := Y)
  apply step (Nat.succ_pos n) (show D*T*D ⊆ S from Finset.subset_union_left) r
    (pull u mf inj eq)
  exact pull_bound u mf inj eq S _ fun z =>
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (small z).le

/-- Equation (4) for X by the partition theorem, independently of Lemmas 1 and 2. -/
theorem stages (e : ET2 G) (T : ℕ → Finset G) (one : ∀ n, 1 ∈ T n)
    (inc : Monotone T) (exh : ∀ g, ∃ n, g ∈ T n) :
    ∃ D L : ℕ → Finset G, ∀ (Y : Type) [MulAction G Y] [MeasurableSpace Y]
      [StandardBorelSpace Y] [MeasurableConstSMul G Y],
        ∃ s : Stages G (fun _ => (Set.univ : Set Y)), s.T = T ∧ s.D = D ∧ s.L = L := by
  choose W hw using uniform_step e
  let D : ℕ → Finset G := Nat.rec {1} fun n d => d * W d (T (n+1)) n * d
  let L : ℕ → Finset G := fun n => Nat.casesOn n {1} fun i => W (D i) (T (i+1)) i * D i
  refine ⟨D,L,?_⟩
  intro Y _ _ _ _
  let s : ∀ n, Approximation Y (D n) := Nat.rec (motive := fun n => Approximation Y (D n))
    (initial G Y) (fun n r => ((hw _ (T (n+1)) n).2 Y r).choose)
  have a (n : ℕ) : (∀ x y, (s n).rel x y → (s (n+1)).rel x y) ∧
      ∃ m, BorelTransfer (L (n+1)) (errors (s (n+1)).rel (T (n+1))) Set.univ (n+1) m :=
    ((hw _ (T (n+1)) n).2 Y (s n)).choose_spec
  refine ⟨⟨fun n => (s n).rel,T,L,D,rfl,fun _ => MeasurableSet.univ,fun n => (s n).eqv,
    fun n => (s n).borel,?_,fun n => (s n).moves,inc,exh,one,fun n => (s n).one,?_,?_⟩,
    rfl,rfl,rfl⟩
  · intro n k le x y t
    induction le with
    | refl => exact t
    | step h ih => exact (a _).1 x y ih
  · rintro (_|i) hi
    · omega
    exact Finset.mem_mul.mpr ⟨_,(hw _ _ _).1,_,(s i).one,one_mul _⟩
  rintro (_|i) hi _ _
  · omega
  rw [Set.univ_inter]
  exact (a i).2

end Tiles
end SparseErrors
