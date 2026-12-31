import FiniteSeries.Words
import Mathlib.GroupTheory.Nilpotent

/-! # §3.1. Collecting one letter in a nilpotent group -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Growth
open Subgroup

/-- Commuting past one letter introduces an error one central level lower. -/
theorem lower {d : ℕ} {x : G} (h : x ∈ upperCentralSeries G (d+1)) (a : G) :
    x⁻¹*a⁻¹*x*a ∈ upperCentralSeries G d := by
  have z := mem_upperCentralSeries_succ_iff.mp ((upperCentralSeries _ _).inv_mem h) a⁻¹
  simpa only [commutatorElement_def,inv_inv] using z

theorem expand {d : ℕ} {V : Finset G} (a : G)
    (h : ∀ x ∈ V, x ∈ upperCentralSeries G (d+1)) :
    ∃ E : Finset G, 1 ∈ E ∧ (∀ x ∈ E, x ∈ upperCentralSeries G d) ∧
      ∀ n k : ℕ, k ≤ n → ∀ x ∈ V, (a^k)⁻¹*x*a^k ∈ (V ∪ E)^((n+1)^(d+1)) := by
  induction d generalizing V with
  | zero =>
    refine ⟨{1},by simp,fun x hx => (Finset.mem_singleton.mp hx).symm ▸
      (upperCentralSeries G 0).one_mem,?_⟩
    intro n k _ x hx
    have e := lower (h x hx) (a^k)
    rw [upperCentralSeries_zero,mem_bot] at e
    have p : (a^k)⁻¹*x*a^k = x := by
      rw [← one_mul ((a^k)⁻¹*x*a^k),← mul_inv_cancel x]
      conv_lhs => rw [show x*x⁻¹*((a^k)⁻¹*x*a^k) = x*(x⁻¹*(a^k)⁻¹*x*a^k) by group,e]
      simp
    rw [p,pow_one,pow_succ']
    exact Finset.mem_mul.mpr ⟨_,Finset.mem_union_left _ hx,_,Finset.one_mem_pow
      (Finset.mem_union_right _ (Finset.mem_singleton_self _)),mul_one _⟩
  | succ d ih =>
    let U := V.image fun x => x⁻¹*a⁻¹*x*a
    have u : ∀ x ∈ U, x ∈ upperCentralSeries G (d+1) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact lower (h _ hy) a
    obtain ⟨E,one,sub,c⟩ := ih u
    let B := V ∪ (U ∪ E)
    have b : 1 ∈ B := Finset.mem_union_right _ (Finset.mem_union_right _ one)
    refine ⟨U ∪ E,Finset.mem_union_right _ one,?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with l|r
      · exact u x l
      exact upperCentralSeries_mono G (Nat.le_succ _) (sub x r)
    intro n k p x hx
    let m := (n+1)^(d+1)
    have aux (i : ℕ) (l : i ≤ n) : (a^i)⁻¹*x*a^i ∈ B^(m*(i+1)) := by
      induction i with
      | zero =>
        simp only [pow_zero,inv_one,mul_one,one_mul,Nat.zero_add]
        have w : x ∈ B^1 := by rw [pow_one];exact Finset.mem_union_left _ hx
        exact Finset.pow_subset_pow_right b (show 1 ≤ m from pow_pos (Nat.succ_pos _) _) w
      | succ i t =>
        have y := t (by omega)
        have z := c n i (by omega) _ (Finset.mem_image_of_mem _ hx)
        have e : (a^i)⁻¹*(x⁻¹*a⁻¹*x*a)*a^i ∈ B^m :=
          Finset.pow_subset_pow_left (Finset.subset_union_right (s₁ := V)) z
        rw [Nat.mul_succ,pow_add]
        exact Finset.mem_mul.mpr ⟨_,y,_,e,by rw [pow_succ' a];group⟩
    rw [pow_succ (n+1)]
    exact Finset.pow_subset_pow_right b (Nat.mul_le_mul_left m (Nat.succ_le_succ p)) (aux k p)

end Growth
end FiniteSeries
