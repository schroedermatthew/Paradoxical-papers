import SparseErrors.Axis
import SparseErrors.Spread
import Mathlib.Data.Int.Interval

/-! # §5.1. Increasing dyadic squares and the boundary estimate -/

noncomputable section
namespace SparseErrors.Axis
open scoped Classical Pointwise
open Set Filter Topology

abbrev Plane := ℤ × ℤ
abbrev Move := Multiplicative Plane

def side (n : ℕ) (x : ℤ) := Finset.Ico (x / n * n) (x / n * n + n)
def square (n : ℕ) (x : Plane) := side n x.1 ×ˢ side n x.2
def grid (n : ℕ) (x y : Plane) := y ∈ square n x

theorem side_card (n) (x) : (side n x).card = n := by
  simp [side]

theorem square_card (n) (x) : (square n x).card = n*n := by
  simp [square,side_card]

variable {n : ℕ}

theorem side_iff (hn : 0 < n) (x y : ℤ) : y ∈ side n x ↔ x / n = y / n := by
  have p := Nat.cast_pos (α := ℤ) |>.mpr hn
  rw [side,Finset.mem_Ico,eq_comm (a := x / n), Int.ediv_eq_iff_of_pos p]

theorem grid_iff (hn : 0 < n) (x y) :
    grid n x y ↔ x.1 / n = y.1 / n ∧ x.2 / n = y.2 / n := by
  rw [grid,square,Finset.mem_product,side_iff hn,side_iff hn]

theorem eqv (hn : 0 < n) : Equivalence (grid n) := by
  refine ⟨fun _ => (grid_iff hn _ _).mpr ⟨rfl,rfl⟩,?_,?_⟩
  · intro x y h
    simp only [grid_iff hn] at *
    exact ⟨h.1.symm,h.2.symm⟩
  intro x y z h t
  simp only [grid_iff hn] at *
  exact ⟨h.1.trans t.1,h.2.trans t.2⟩

theorem dyadic : Exhausts (fun i => grid (2^i)) same := by
  have p (i : ℕ) : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
  refine ⟨fun i => eqv (p i),fun _ => Set.Countable.measurableSet (Set.to_countable _),
    fun i x => (square (2^i) x).finite_toSet,?_,?_⟩
  · intro i j le x y e
    induction le with
    | refl => exact e
    | @step m _ ih =>
      rw [grid_iff (p m)] at ih
      rw [grid_iff (p _),pow_succ,Nat.cast_mul]
      rw [← Int.ediv_ediv_of_nonneg (Nat.cast_nonneg _),
        ← Int.ediv_ediv_of_nonneg (x := y.1) (Nat.cast_nonneg _),
        ← Int.ediv_ediv_of_nonneg (x := x.2) (Nat.cast_nonneg _),
        ← Int.ediv_ediv_of_nonneg (x := y.2) (Nat.cast_nonneg _),ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  intro x y
  simp only [grid_iff (p _),Nat.cast_pow,Nat.cast_ofNat]
  exact (limit _ _).symm

def strip (n r : ℕ) (x : ℤ) :=
  let a := x / n * n
  Finset.Ico a (a+r) ∪ Finset.Ico (a+n-r) (a+n)

theorem strip_card (n r x) : (strip n r x).card ≤ 2*r := by
  unfold strip
  apply le_trans (Finset.card_union_le _ _)
  rw [Int.card_Ico,Int.card_Ico]
  omega

theorem leaves_side (n r) (x z t : ℤ) (hx : x ∈ side n z)
    (ht : t.natAbs ≤ r) (out : t+x ∉ side n z) : x ∈ strip n r z := by
  simp only [side,strip,Finset.mem_union,Finset.mem_Ico] at *
  omega

def rim (n r : ℕ) (z : Plane) :=
  strip n r z.1 ×ˢ side n z.2 ∪ side n z.1 ×ˢ strip n r z.2

theorem rim_card (n r z) : (rim n r z).card ≤ 4*r*n := by
  unfold rim
  apply le_trans (Finset.card_union_le _ _)
  rw [Finset.card_product,Finset.card_product,side_card,side_card,Nat.mul_comm n]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right n (strip_card n r _))
    (Nat.mul_le_mul_right n (strip_card n r _)))
  rw [← Nat.add_mul,← Nat.add_mul]

def size (g : Move) := max g.toAdd.1.natAbs g.toAdd.2.natAbs

theorem leaves_square (n r) (x z : Plane) (t : Move) (hx : x ∈ square n z)
    (ht : size t ≤ r) (out : t • x ∉ square n z) : x ∈ rim n r z := by
  obtain ⟨u,v⟩ := Finset.mem_product.mp hx
  change t.toAdd + x ∉ square n z at out
  rw [square,Finset.mem_product] at out
  rw [rim,Finset.mem_union,Finset.mem_product,Finset.mem_product]
  by_cases a : t.toAdd.1 + x.1 ∈ side n z.1
  · exact .inr ⟨u,leaves_side n r _ _ _ v (max_le_iff.mp ht).2 (fun h => out ⟨a,h⟩)⟩
  exact .inl ⟨leaves_side n r _ _ _ u (max_le_iff.mp ht).1 a,v⟩

end SparseErrors.Axis
