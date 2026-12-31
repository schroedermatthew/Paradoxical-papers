import SubexponentialRanks.Entrance
import SubexponentialRanks.Potential

/-! # §4. Equation (8) by telescoping a bounded run potential -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Marking
variable {X : Type} [MeasurableSpace X] {R : X → X → Prop} {w g t : X → ℕ}

theorem segment {i L : ℕ} {ε : ℝ} (e : 0 < ε) (T : Stage R w i L ε)
    (positive : ∀ x, 1 ≤ g x)
    (inside : ∀ x, Y R w x → g x ≤ i+1 → x ∈ D R w i)
    (pay : ∀ x y, R x y → Y R w x → x ∉ D R w i → y ∈ D R w i → T.H y ≤ g x)
    (low : ∀ k x, t x = k+1 → g x ≤ k+1)
    (bound : ∀ x n, number (fun y => t y = i+1) (fun j => T.P^[j] x) n ≤ (n:ℝ)/(L:ℝ) + 2)
    (z : ℕ → X) (r : Ray R z) (a : ∀ j, Y R w (z j)) (n : ℕ) :
    number (fun y => t y = i+1) z n ≤
      (1/(L:ℝ)+2*ε)*n + 4*weight g t z (i+1) n + 2 + 2*T.H (z 0) := by
  let M (x) := t x = i+1
  obtain ⟨V,p,b,k⟩ := potential (P := T.P) (M := M) bound
  let W (x) := if x ∈ D R w i then V x + 2*T.H x else 0
  have pos (x) : 0 ≤ W x := ite_nonneg (add_nonneg (p _) (by linarith [T.positive x])) le_rfl
  have up (x) : W x ≤ 2 + 2*T.H x := by unfold W; split <;> linarith [b x,T.positive x]
  let u (x) : ℝ := if free t (i+1) x then g x else 0
  have step (x y : X) (xy : R x y) (h : Y R w x) :
      point M x + (W y - W x) ≤ (1/(L:ℝ)+2*ε) + 4*u x := by
    have d : 0 ≤ 1/(L:ℝ) := by positivity
    have f : 0 ≤ u x := ite_nonneg (Nat.cast_nonneg _) le_rfl
    by_cases hx : x ∈ D R w i
    · have xw : W x = V x + 2*T.H x := ite_eq_left hx
      by_cases hy : y ∈ D R w i
      · have yw : W y = V y + 2*T.H y := ite_eq_left hy
        have sc := T.score x hx y hy xy
        by_cases j : y = T.P x
        · rw [ite_eq_left j] at sc
          linarith [k x,congrArg V j]
        rw [ite_eq_right j] at sc
        linarith [k x,p (T.P x),b y]
      have yw : W y = 0 := ite_eq_right hy
      linarith [k x,p (T.P x),T.positive x]
    have l : i+1 < g x := lt_of_not_ge (fun k => hx (inside x h k))
    have fr : free t (i+1) x := by
      rcases Nat.eq_zero_or_pos (t x) with q|q
      · exact .inl q
      have z := low (t x - 1) x (by omega)
      exact .inr (by omega)
    have no : ¬ M x := fun q => l.not_ge (low i x q)
    have xu : u x = g x := ite_eq_left fr
    have xp : 1 ≤ (g x:ℝ) := by exact_mod_cast positive x
    rw [point,ite_eq_right no,xu]
    by_cases hy : y ∈ D R w i
    · linarith [pos x,up y,pay x y xy h hx hy]
    have yw : W y = 0 := ite_eq_right hy
    linarith [pos x]
  have q := Finset.sum_le_sum (s := Finset.range n) (fun j _ => step _ _ (r j) (a j))
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun j => W (z j)),Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at q
  change (∑ j ∈ Finset.range n, point M (z j)) ≤
    (1/(L:ℝ)+2*ε)*n + 4*(∑ j ∈ Finset.range n, u (z j)) + 2 + 2*T.H (z 0)
  linarith [pos (z n),up (z 0)]

end Marking
end SubexponentialRanks
