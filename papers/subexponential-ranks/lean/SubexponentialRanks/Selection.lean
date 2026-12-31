import SubexponentialRanks.Branches
import SubexponentialRanks.NeighborSums

/-! # §3.1. A Borel maximizing predictor on the actual continuation domain -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Branch
variable {X : Type} [MeasurableSpace X] {R : X → X → Prop}
    {A : Set X} {w : X → ℕ} {i : ℕ}

theorem measurable_count [StandardBorelSpace ↥(Live R A w i)] (G : LocallyFinite R) (n : ℕ) :
    Measurable fun x : ↥(Live R A w i) => (N x n : ℝ) := by
  induction n with
  | zero =>
    simp_rw [zero]
    exact measurable_const
  | succ n ih =>
    simp_rw [more G,Nat.cast_sum]
    exact measurable_sum (internal G A w i) ih

theorem select [StandardBorelSpace ↥(Live R A w i)] (G : LocallyFinite R)
    (pass : ∀ x ∈ A, Pass R A w x) (e : 0 < i) {ε : ℝ} (p : 0 < ε) :
    ∃ (P : ↥(Live R A w i) → ↥(Live R A w i)) (v : ↥(Live R A w i) → ℝ),
      Measurable P ∧ Measurable v ∧ (∀ x, R x.val (P x).val) ∧ (∀ x, 0 ≤ v x) ∧
      ∀ x y, R x.val y.val → v y - v x ≤ ε - (if y = P x then 0 else 1) := by
  have m : Measurable (fun x : ↥(Live R A w i) => score ε (N x)) :=
    Measurable.tsum fun n => measurable_const.mul (measurable_count G n)
  have hit (x : ↥(Live R A w i)) : ∃ y : ↥(Live R A w i), R x.val y.val := by
    obtain ⟨y,g,r⟩ := next x.prop
    exact ⟨⟨y,g⟩,r⟩
  obtain ⟨P,mp,b,k⟩ := maximizing (internal G A w i) hit m
  have a := counts G pass e
  refine ⟨P,H ε N,mp,m.log.div_const _,b,?_,?_⟩
  · intro x
    exact Real.logb_nonneg (by norm_num) (score_one (a.slow _) (a.zero _) p)
  · intro x y t
    have q := edge_cost a p (P := P) (fun x => (mem G _ _).mpr (b x))
      (fun x y h => k x y ((mem G _ _).mp h)) ((mem G _ _).mpr t)
    by_cases h : y = P x <;> simpa only [h, ↓reduceIte] using q

end Branch
end SubexponentialRanks
