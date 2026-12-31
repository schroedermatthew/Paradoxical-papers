import Mathlib.Tactic.Positivity
import Paper7.SparseBase

/-!
# Paper 7, §13.3. Hall inequalities for the remaining graph

One only needs to check clusters. At step n we also keep a quantitative
bound on their neighbor counts. The bound at the next step already
implies Hall's inequality for sets of size at least scale n.
-/

open Finset Classical
namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W) [Fintype I]

private theorem subset_neighbors {U : Set W} {A B : Finset W} (h : A ⊆ B) :
    C.N U A ⊆ C.N U B := by
  intro z hz
  obtain ⟨hu,x,hx,e⟩ := C.mem_N.mp hz
  exact C.mem_N.mpr ⟨hu,x,h hx,e⟩

/-- A minimal finite violation of Hall must be a cluster. Otherwise
the two smaller tests give disjoint sets of neighbors. -/
theorem hall_clusters {U : Set W}
    (h : ∀ A : Finset W, (∀ x ∈ A, x ∈ U) → C.Cluster A → A.card ≤ (C.N U A).card) :
    C.Hall U := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hu
    by_contra bad
    apply bad
    apply h A hu
    refine ⟨card_pos.mp (by omega),fun s hs ne proper => ?_⟩
    by_contra split
    apply bad
    have a := ih s (Finset.ssubset_iff_subset_ne.mpr ⟨hs,proper⟩) (fun x hx => hu x (hs hx))
    have b := ih (A \ s) (sdiff_ssubset hs ne) (fun x hx => hu x (mem_sdiff.mp hx).1)
    have disj : Disjoint (C.N U s) (C.N U (A \ s)) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨_,x,hx,e⟩ := C.mem_N.mp hz
      obtain ⟨_,y,hy,f⟩ := C.mem_N.mp hz'
      exact split ⟨x,hx,y,(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2,z,e,f⟩
    have sub : C.N U s ∪ C.N U (A \ s) ⊆ C.N U A :=
      union_subset_iff.mpr ⟨C.subset_neighbors hs,C.subset_neighbors sdiff_subset⟩
    have le := card_le_card sub
    rw [card_union_of_disjoint disj] at le
    have := card_sdiff_add_card_eq_card hs
    omega

def Reserve (n : ℕ) (U : Set W) :=
  C.Hall U ∧ ∀ A : Finset W, (∀ x ∈ A, x ∈ U) → C.Cluster A →
    A.card + 2^n * A.card ≤ 2^n * ((C.N U A).card + n)

theorem reserve_zero (h : ∀ A : Finset W, 2*A.card ≤ (C.N Set.univ A).card) :
    C.Reserve 0 Set.univ := by
  constructor
  · intro A _
    have := h A
    omega
  · intro A _ _
    simpa [two_mul] using h A

def scale (n : ℕ) := 2^(n+1) * (n+1)

/-- The old count b consists of d remaining neighbors and m lost ones. -/
theorem reserve_bound {a b d m n : ℕ}
    (old : a + 2^n * a ≤ 2^n * (b+n)) (part : b = d+m)
    (loss : m ≤ 1 ∨ scale n * m ≤ a) :
    a + 2^(n+1) * a ≤ 2^(n+1) * (d+(n+1)) ∧ (scale n ≤ a → a ≤ d) := by
  have cost : 2^(n+1) * m ≤ 2^(n+1) + a := by
    rcases loss with h|h
    · have t := Nat.mul_le_mul_left (2^(n+1)) h
      omega
    · have t : 2^(n+1) ≤ scale n := by
        unfold scale
        exact Nat.le_mul_of_pos_right _ (by omega)
      exact ((Nat.mul_le_mul_right m t).trans h).trans (Nat.le_add_left _ _)
  have next : a + 2^(n+1) * a ≤ 2^(n+1) * (d+(n+1)) := by
    rw [part,mul_add,mul_add] at old
    rw [mul_add,mul_add]
    simp only [pow_succ',mul_assoc,mul_one] at cost ⊢
    omega
  refine ⟨next,fun big => ?_⟩
  unfold scale at big
  rw [mul_add] at next
  exact Nat.le_of_mul_le_mul_left (by omega : 2^(n+1) * a ≤ 2^(n+1) * d) (by positivity)

end Paper7.Sparse.Chart
