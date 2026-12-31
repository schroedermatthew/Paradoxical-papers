import ExceptionalSets.Counting
import ExceptionalSets.Waiting
import Mathlib.Tactic.Linarith

/-! # §§1–3. The first conclusion of Theorem 1 and the single-scale estimate -/

noncomputable section
open Set
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

/-- Lemma 2 for an exhaustion on the actual Borel subspace. -/
theorem lemma2 {u : ℤ_[p]ˣ} {X : Set ℤ_[p]} (H : Exhaustion (generators u) X) :
    IsClosed H.stages.F ∧ IsNowhereDense H.stages.F ∧ Blocks (generators u) H.stages.F :=
  H.stages.lemma2

/-- First part of Theorem 1. Infinite order is not needed for this part. -/
theorem theorem1_core {u : ℤ_[p]ˣ} {X : Set ℤ_[p]} (H : Exhaustion (generators u) X) :
    IsClosed H.stages.F ∧ IsNowhereDense H.stages.F ∧
      ∃ K ⊆ H.stages.F, K.Nonempty ∧ IsCompact K ∧ Minimal (generators u) K :=
  ⟨(lemma2 H).1,(lemma2 H).2.1,compact_core u H.stages⟩

/-- The bound of Lemma 4 is uniform over all blockers and precisions once
the integer h separating the binary sums is fixed. -/
theorem lemma4_of_independent (u β : ℤ_[p]ˣ) (b : ℤ_[p]) {h : ℕ} (a : Independent β h) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y, Blocks (normalized u β b) Y →
      ∀ s : ℕ, 1 ≤ s → c*(p:ℝ)^s / s ≤ count s Y := by
  let l := Real.logb 2 p
  have hl : 0 < l := Real.logb_pos (by norm_num) (by exact_mod_cast hp.out.one_lt)
  let D : ℝ := 2*(2*(h:ℝ)+1)*(l+1)+1
  have dp : 0 < D := by unfold D; positivity
  refine ⟨1/D,by positivity,?_⟩
  intro Y bl s pos
  have ss : 1 ≤ (s:ℝ) := by exact_mod_cast pos
  let n := ⌊(s:ℝ)*l⌋₊
  have f : (n:ℝ) ≤ s*l := Nat.floor_le (by positivity)
  have g : (n:ℝ)+1 ≤ (l+1)*s := by linarith
  have bound : (2:ℝ)*((2*h+1)*(n+1))+1 ≤ D*s := by
    unfold D
    linarith [mul_le_mul_of_nonneg_left g (show 0 ≤ 2*(2*(h:ℝ)+1) by positivity)]
  have main : (p:ℝ)^s ≤ (2*((2*(h:ℝ)+1)*((n:ℝ)+1))+1)*count s Y := by
    exact_mod_cast lemma4_bound a bl pos
  rw [one_div,div_le_iff₀ (by positivity),inv_mul_le_iff₀ dp]
  exact main.trans ((mul_le_mul_of_nonneg_right bound (by positivity)).trans (by
    rw [mul_assoc,mul_comm (s:ℝ)]))

end ExceptionalSets
