import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Lattice.Nat
import Paper7.SparseBase

/-!
# Paper 7, §13.3. Growth in a cluster

Starting at a neighbor of a cluster, each increase in the distance
allowance by two reaches a new cluster vertex unless all are reached.
Keeping the side condition in this count also distinguishes the two
endpoints of an edge when packing these neighborhoods.
-/

noncomputable section
open Finset Classical
namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W)

private theorem bool_same {a b c : Bool} (h : a ≠ c) (g : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem edge_facts {x y : W} (h : C.edge x y) :
    C.Dist x y 1 ∧ C.side x ≠ C.side y := by
  obtain ⟨hne,i,rfl⟩ := h
  exact ⟨C.dist_step i x,(C.flip i x hne.symm).symm⟩

/-- Portion of A reached from y within 2k+1 steps on the opposite side. -/
def portion (A : Finset W) (y : W) (k : ℕ) :=
  A.filter fun x => C.Dist y x (2*k+1) ∧ C.side x ≠ C.side y

theorem mem_portion {A : Finset W} {y x : W} {k : ℕ} :
    x ∈ C.portion A y k ↔ x ∈ A ∧ C.Dist y x (2*k+1) ∧ C.side x ≠ C.side y :=
  mem_filter

theorem portion_subset (A : Finset W) (y : W) (k : ℕ) : C.portion A y k ⊆ A :=
  filter_subset _ _

section Growth
variable [Fintype I]

theorem portion_nonempty {A : Finset W} {y : W} (hy : y ∈ C.N Set.univ A) (k : ℕ) :
    (C.portion A y k).Nonempty := by
  obtain ⟨_,x,hx,he⟩ := (C.mem_N).mp hy
  obtain ⟨d,s⟩ := C.edge_facts he
  exact ⟨x,(C.mem_portion).mpr ⟨hx,C.dist_mono (C.dist_symm d) (by omega),s⟩⟩

theorem portion_grow {A : Finset W} (h : C.Cluster A) {y : W}
    (hy : y ∈ C.N Set.univ A) (k : ℕ) (ne : C.portion A y k ≠ A) :
    (C.portion A y k).card < (C.portion A y (k+1)).card := by
  obtain ⟨x,hx,u,hu,missing,z,hxz,huz⟩ := h.2 _ (C.portion_subset _ _ _)
    (C.portion_nonempty hy k) ne
  obtain ⟨_,d,s⟩ := (C.mem_portion).mp hx
  obtain ⟨dx,sx⟩ := C.edge_facts hxz
  obtain ⟨du,su⟩ := C.edge_facts huz
  have fresh : u ∈ C.portion A y (k+1) := by
    have reach := C.dist_trans (C.dist_trans d dx) (C.dist_symm du)
    exact (C.mem_portion).mpr ⟨hu,C.dist_mono reach (by omega),by rw [bool_same su sx];exact s⟩
  refine card_lt_card ⟨?_,fun sub => missing (sub fresh)⟩
  intro v hv
  obtain ⟨ha,hd,hs⟩ := (C.mem_portion).mp hv
  exact (C.mem_portion).mpr ⟨ha,C.dist_mono hd (by omega),hs⟩

theorem portion_size {A : Finset W} (h : C.Cluster A) {y : W}
    (hy : y ∈ C.N Set.univ A) (k : ℕ) :
    min (k+1) A.card ≤ (C.portion A y k).card := by
  induction k with
  | zero => exact min_le_of_left_le (card_pos.mpr (C.portion_nonempty hy 0))
  | succ k ih =>
    by_cases e : C.portion A y k = A
    · apply min_le_of_right_le
      apply card_le_card
      intro x hx
      obtain ⟨ha,hd,hs⟩ := (C.mem_portion).mp (show x ∈ C.portion A y k by rwa [e])
      exact (C.mem_portion).mpr ⟨ha,C.dist_mono hd (by omega),hs⟩
    · have := C.portion_grow h hy k e
      omega

theorem near_cluster {A : Finset W} (h : C.Cluster A) {y : W}
    (hy : y ∈ C.N Set.univ A) {x : W} (hx : x ∈ A) :
    C.Dist y x (2*A.card+1) := by
  have eq : C.portion A y A.card = A :=
    eq_of_subset_of_card_le (C.portion_subset _ _ _) (by simpa using C.portion_size h hy A.card)
  exact ((C.mem_portion).mp (show x ∈ C.portion A y A.card by rwa [eq])).2.1

end Growth

/-- A removed point is either the chosen starting point or its paired endpoint. -/
private theorem representative {S : Set W} {i : I} {y : W}
    (hy : y ∈ S ∪ (C.τ i) '' S) :
    ∃ a ∈ S, C.Dist a y 1 ∧ (y = a ∨ y = C.τ i a) := by
  rcases hy with h|⟨a,ha,rfl⟩
  · exact ⟨y,h,C.dist_mono (C.dist_refl y) (by omega),.inl rfl⟩
  · exact ⟨a,ha,C.dist_step _ _,.inr rfl⟩

private theorem same_endpoint {a y z : W} {i : I}
    (hy : y = a ∨ y = C.τ i a) (hz : z = a ∨ z = C.τ i a)
    (side : C.side y = C.side z) : y = z := by
  rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
  · rfl
  · exact by_contra fun ne => C.flip i _ (fun e => ne e.symm) side.symm
  · exact by_contra fun ne => C.flip i _ ne side
  · rfl

/-- Distinct removed neighbors have disjoint portions. For endpoints of
the same edge the side condition excludes a common vertex. -/
theorem portion_disjoint {A : Finset W} {S : Set W} {k : ℕ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, C.Dist x y (4*k+6) → x = y)
    (i : I) (M : Finset W) (hd : ∀ x ∈ M, x ∈ S ∪ (C.τ i) '' S) :
    (M : Set W).PairwiseDisjoint (fun y => C.portion A y k) := by
  intro y hy z hz ne
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,dy,sy⟩ := (C.mem_portion).mp hx
  obtain ⟨_,dz,sz⟩ := (C.mem_portion).mp hx'
  obtain ⟨a,ha,da,ey⟩ := C.representative (hd y hy)
  obtain ⟨b,hb,db,ez⟩ := C.representative (hd z hz)
  have d := C.dist_trans (C.dist_trans da dy) (C.dist_symm (C.dist_trans db dz))
  obtain rfl := sep a ha b hb (C.dist_mono d (by omega))
  exact ne (C.same_endpoint ey ez (bool_same sy.symm sz.symm))

variable [Fintype I]

theorem portion_packing {A : Finset W} (h : C.Cluster A) {S : Set W} {k : ℕ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, C.Dist x y (4*k+6) → x = y)
    (i : I) (M : Finset W) (hm : M ⊆ C.N Set.univ A)
    (hd : ∀ x ∈ M, x ∈ S ∪ (C.τ i) '' S) :
    min (k+1) A.card * M.card ≤ A.card := by
  have disj := C.portion_disjoint (A := A) sep i M hd
  calc
    _ = ∑ _y ∈ M, min (k+1) A.card := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ M, (C.portion A y k).card :=
      sum_le_sum fun y hy => C.portion_size h (hm hy) k
    _ = (M.biUnion fun y => C.portion A y k).card := (card_biUnion disj).symm
    _ ≤ A.card := by
      apply card_le_card
      intro x hx
      obtain ⟨y,_,hxy⟩ := mem_biUnion.mp hx
      exact C.portion_subset _ _ _ hxy

theorem loss {A : Finset W} (h : C.Cluster A) {S : Set W} {k : ℕ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, C.Dist x y (4*k+6) → x = y)
    (i : I) (M : Finset W) (hm : M ⊆ C.N Set.univ A)
    (hd : ∀ x ∈ M, x ∈ S ∪ (C.τ i) '' S) :
    M.card ≤ 1 ∨ k*M.card ≤ A.card := by
  have pack := C.portion_packing h sep i M hm hd
  by_cases e : k ≤ A.card
  · exact .inr (le_trans (Nat.mul_le_mul_right _ (le_min (Nat.le_succ k) e)) pack)
  · rw [min_eq_right (by omega : A.card ≤ k+1)] at pack
    left
    exact Nat.le_of_mul_le_mul_left (by simpa using pack) (card_pos.mpr h.1)

theorem small_loss {A : Finset W} (h : C.Cluster A) {S : Set W} {k : ℕ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, C.Dist x y (4*k+6) → x = y)
    (i : I) (M : Finset W) (hm : M ⊆ C.N Set.univ A)
    (hd : ∀ x ∈ M, x ∈ S ∪ (C.τ i) '' S) (small : A.card < k) :
    M.card ≤ 1 := by
  have pack := C.portion_packing h sep i M hm hd
  rw [min_eq_right (by omega : A.card ≤ k+1)] at pack
  exact Nat.le_of_mul_le_mul_left (by simpa using pack) (card_pos.mpr h.1)

end Paper7.Sparse.Chart
