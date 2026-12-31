import SubexponentialRanks.Sparse
import SubexponentialRanks.Selection

/-! # §3.1. The cap-dependent constants and the cost adjustment -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Marking
theorem parameters (i : ℕ) : ∃ (L : ℕ) (ε : ℝ), 2 ≤ L ∧ 0 < ε ∧
    ((i:ℝ)+1) * C i * (1/(L:ℝ) + 2*ε) ≤ 1/2 ∧
    2 * ((i:ℝ)+1) * C i * Orbit.J (i+1) L * ε ≤ 1 := by
  let a := ((i:ℝ)+1) * C i
  have p : 0 < a := mul_pos (by positivity) (C_pos i)
  obtain ⟨L,h⟩ := exists_nat_gt (4*a+2)
  have l : 2 ≤ L := by exact_mod_cast (show (2:ℝ) ≤ L by linarith)
  let j := (Orbit.J (i+1) L : ℝ)
  have q : 0 ≤ j := Nat.cast_nonneg _
  let ε := 1/(8*a*(j+1))
  have e : 0 < ε := by unfold ε; positivity
  have b : 8*a*(j+1)*ε = 1 := mul_div_cancel₀ _ (by positivity)
  have d : a*(1/(L:ℝ)) ≤ 1/4 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by linarith : 0 < (L:ℝ))]
    linarith
  have u := mul_nonneg (mul_nonneg p.le q) e.le
  refine ⟨L,ε,l,e,?_,?_⟩
  · change a*(1/(L:ℝ)+2*ε) ≤ _
    linarith only [d,b,u]
  rw [mul_assoc (2:ℝ) ((i:ℝ)+1)]
  change 2*a*j*ε ≤ 1
  linarith only [b,u,mul_pos p e]

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

theorem adjust (G : LocallyFinite R) (F : LocallyFinite (flip R)) {w : X → ℕ}
    (m : Measurable w) (pass : ∀ x, Pass R univ w x) :
    ∃ v : X → ℕ, Measurable v ∧ (∀ x, Pass R univ v x) ∧ ∀ x, {y | R y x}.ncard ≤ v x := by
  let d (x) := {y | R y x}.ncard
  have real : Measurable fun x => (d x : ℝ) := by
    have q := measurable_sum F (measurable_const (a := (1:ℝ)))
    have eq (x) : (d x : ℝ) = ∑ _y ∈ (F.finite x).toFinset, (1:ℝ) := by
      change (({y | flip R x y}.ncard):ℝ) = _
      rw [ncard_eq_toFinset_card _ (F.finite _)]
      simp
    simp_rw [eq]
    exact q
  have md : Measurable d := by
    apply measurable_to_countable'
    intro n
    have eq : d ⁻¹' {n} = {x | (d x:ℝ) = n} := by ext; simp
    rw [eq]
    exact (real.eq measurable_const).setOf
  let v (x) := max (w x) (d x)
  refine ⟨v,m.max md,?_,fun x => le_max_right _ _⟩
  intro x i l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (pass x i l)
  · intro n
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)
  intro n
  have sub : prefixes R univ v i n x ⊆ prefixes R univ w i n x := by
    rintro u ⟨z,e,r,g,k⟩
    exact ⟨z,e,r,fun j => ⟨trivial,(max_le_iff.mp (g j).2).1⟩,k⟩
  exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
    (by positivity) (add_le_add_right (Nat.cast_le.mpr
      (ncard_le_ncard sub (prefixes_finite G _ _ _ _ _))) 1)) (Nat.cast_nonneg _)

end Marking
end SubexponentialRanks
