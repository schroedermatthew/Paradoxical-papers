import LampQueries.Addresses
import LampQueries.Exit

/-! # §5. The relative boundary for each of the three tests -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Box

variable {N : ℕ} {s : W}

theorem product_exit (g h : W) :
    (window N (g*h) \ window N 1).card ≤
      (window N g \ window N 1).card + (window N h \ window N 1).card := by
  have inc : window N (g*h) \ window N 1 ⊆
      (window N g \ window N 1).image (h⁻¹*·) ∪ (window N h \ window N 1) := by
    intro x hx
    obtain ⟨m,b⟩ := mem_sdiff.mp hx
    rw [moved,mul_assoc] at m
    by_cases a : h*x ∈ window N 1
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(moved h).mpr a,b⟩)
    refine mem_union_left _ (mem_image.mpr ⟨h*x,mem_sdiff.mpr ⟨(moved g).mpr m,a⟩,?_⟩)
    simp
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

def edge (A B : Finset W) := (A \ B) ∪ (B \ A)

theorem boundary (pos : 0 < N) (hs : Moves s) :
    N * (edge (window N 1) (window N s)).card ≤ 4*(window N 1).card := by
  have a : N * (window N s \ window N 1).card ≤ 2*(window N 1).card := by
    rcases hs with rfl|rfl|rfl
    · have := exit_t pos; omega
    · have := exit_a pos; omega
    refine (Nat.mul_le_mul_left N (product_exit t a)).trans ?_
    rw [Nat.mul_add,two_mul]
    exact Nat.add_le_add (exit_t pos) (exit_a pos)
  have eq : (window N 1 \ window N s).card = (window N s \ window N 1).card := by
    rw [card_sdiff,card_sdiff,inter_comm,card,card]
  refine (Nat.mul_le_mul_left N (card_union_le _ _)).trans ?_
  rw [eq,Nat.mul_add]
  omega

theorem union_size (N : ℕ) (s : W) :
    (window N 1 ∪ window N s).card ≤ 2*N^(N+1) := by
  refine (card_union_le _ _).trans ?_
  rw [card,card,two_mul]

end LampQueries.Box
