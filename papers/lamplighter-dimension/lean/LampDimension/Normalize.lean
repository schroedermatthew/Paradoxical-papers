import LampDimension.Tiles

/-! # §5.1. Normalize at the strip bottom and discard one residue per lamp -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Strip
open Bernoulli
variable {s : ℕ}

abbrev v (s : ℕ) := 4*s+1
abbrev Fam (s : ℕ) := Fin 2 × Fin (v s+1)
def row (s : ℕ) (x : W) := x.height / s
def delta (s : ℕ) (x : W) := row s x * s - x.height
def bottom (s : ℕ) (x : W) := T (delta s x) * x
def inside (s : ℕ) (j : ℤ) := -(2*(s:ℤ)) ≤ j ∧ j ≤ 2*(s:ℤ)
def allowed (a : Fam s) (x : W) :=
  row s x % 2 = (a.1.val:ℤ) ∧
  ∀ j, inside s j → (bottom s x).lamps j / s % (↑(v s+1:ℕ):ℤ) ≠ a.2.val
def tag (a : Fam s) (x : W) : ℤ × (ℤ → ℤ) :=
  (row s x,fun j => if inside s j then
    piece s (v s+1:ℕ) a.2.val ((bottom s x).lamps j) else (bottom s x).lamps j)

theorem delta_small (pos : 0 < s) (x : W) :
    -(s:ℤ) ≤ delta s x ∧ delta s x ≤ s := by
  have h := interval (show 0 < (s:ℤ) by omega) x.height
  rw [add_mul] at h
  unfold delta row
  omega

theorem common (s : ℕ) (x : W) : ∃ a : Fam s, allowed a x := by
  let r := row s x % 2
  let skip := fun n : ℕ =>
    (bottom s x).lamps (-(2*(s:ℤ))+n) / s % (↑(v s+1:ℕ):ℤ)
  have h : ((range (v s)).image skip).card < ((range (v s+1)).image Int.ofNat).card := by
    rw [card_image_of_injective (range (v s+1)) (by intro a b e; exact Int.ofNat_inj.mp e),card_range]
    exact card_image_le.trans_lt (by simp)
  obtain ⟨a,ha,miss⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  refine ⟨(⟨r.toNat,by unfold r; omega⟩,⟨k,mem_range.mp hk⟩),?_,?_⟩
  · change row s x % 2 = (r.toNat:ℤ)
    unfold r
    omega
  intro j hj eq
  unfold inside at hj
  apply miss
  refine mem_image.mpr ⟨(j+2*s).toNat,mem_range.mpr (by unfold v; omega),?_⟩
  unfold skip
  rw [show -(2*(s:ℤ)) + ↑(j+2*s).toNat = j by omega]
  exact eq

theorem effect (pos : 0 < s) (x g : W) (hg : short s g)
    (sameRow : row s x = row s (g*x)) (j : ℤ) :
    |(bottom s (g*x)).lamps j - (bottom s x).lamps j| ≤ (s:ℤ) ∧
    (¬ inside s j → (bottom s (g*x)).lamps j = (bottom s x).lamps j) := by
  have b := delta_small pos (g*x)
  have h := word_window hg (-delta s (g*x)+j)
  have eq : -g.height+(-delta s (g*x)+j) = -delta s x+j := by
    unfold delta
    rw [sameRow,mul_height]
    omega
  simp only [bottom,T,mul_lamps,add_apply,translate_apply,Nat.cast_one,one_mul,
    zero_add,eq,add_sub_cancel_right,add_eq_right]
  exact ⟨h.1,fun n => h.2 (by unfold inside at n; omega)⟩

end LampDimension.Strip
