import SubexponentialRanks.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # §3.1. The subexponential continuation series and wrong predictions -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace SubexponentialRanks

def term (ε : ℝ) (N : ℕ → ℕ) (n : ℕ) : ℝ :=
  (2 : ℝ)^(-ε * n) * N n

def score (ε : ℝ) (N : ℕ → ℕ) := ∑' n, term ε N n

/-- The estimate has its own cutoff at each vertex. -/
theorem converges {N : ℕ → ℕ} (h : Slow N) {ε : ℝ} (e : 0 < ε) :
    Summable (term ε N) := by
  let r := (2 : ℝ)^(-(ε/2))
  have geometric : Summable fun n : ℕ => r^n :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have late : ∀ᶠ n in atTop, term ε N n ≤ r^n := by
    filter_upwards [h.eventually (gt_mem_nhds (half_pos e)),eventually_gt_atTop 0] with n l pos
    have a : 0 < (n:ℝ) := Nat.cast_pos.mpr pos
    have t := (div_lt_iff₀ a).mp l
    have b := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (show 0 < 1+(N n:ℝ) by positivity)).mp t.le
    unfold term r
    refine (mul_le_mul_of_nonneg_left (show (N n:ℝ) ≤ 2 ^ (ε / 2 * (n:ℝ)) by linarith)
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_mul_natCast (by norm_num)]
    exact le_of_eq (congrArg (fun x : ℝ => (2:ℝ)^x) (by ring))
  obtain ⟨k,hk⟩ := eventually_atTop.mp late
  apply (summable_nat_add_iff k).mp
  exact Summable.of_nonneg_of_le (fun n => by unfold term; positivity)
    (fun n => hk (n+k) (by omega)) ((summable_nat_add_iff k).mpr geometric)

theorem score_one {N : ℕ → ℕ} (h : Slow N) (z : N 0 = 1) {ε : ℝ} (e : 0 < ε) :
    1 ≤ score ε N := by
  unfold score
  rw [(converges h e).tsum_eq_zero_add]
  have nz : term ε N 0 = 1 := by simp [term,z]
  rw [nz]
  exact le_add_of_nonneg_right (tsum_nonneg fun n => by unfold term; positivity)

variable {X : Type} {S : X → Finset X} {N : X → ℕ → ℕ}

structure PrefixCounts (S : X → Finset X) (N : X → ℕ → ℕ) : Prop where
  zero : ∀ x, N x 0 = 1
  more : ∀ x n, N x (n+1) = ∑ y ∈ S x, N y n
  slow : ∀ x, Slow (N x)

theorem recursion (h : PrefixCounts S N) {ε : ℝ} (e : 0 < ε) (x : X) :
    score ε (N x) = 1 + (2:ℝ)^(-ε) * ∑ y ∈ S x, score ε (N y) := by
  unfold score
  rw [(converges (h.slow x) e).tsum_eq_zero_add,
    show term ε (N x) 0 = 1 from by simp [term,h.zero]]
  have expand (n : ℕ) : term ε (N x) (n+1) =
      (2:ℝ)^(-ε) * ∑ y ∈ S x, term ε (N y) n := by
    simp only [term,h.more,Nat.cast_sum,Nat.cast_add,Nat.cast_one,← Finset.mul_sum]
    rw [show -ε * ((n:ℝ)+1) = -ε + -ε * n by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_assoc]
  simp_rw [expand]
  rw [tsum_mul_left, Summable.tsum_finsetSum (f := fun y => term ε (N y))
    (fun y _ => converges (h.slow y) e)]

def H (ε : ℝ) (N : X → ℕ → ℕ) (x : X) := Real.logb 2 (score ε (N x))

/-- The selected successor maximizes the score. Every other successor
costs one whole bit, even when several maxima tie. -/
theorem edge_cost (h : PrefixCounts S N) {ε : ℝ} (e : 0 < ε)
    {P : X → X} (hit : ∀ x, P x ∈ S x)
    (best : ∀ x y, y ∈ S x → score ε (N y) ≤ score ε (N (P x)))
    {x y : X} (edge : y ∈ S x) :
    H ε N y - H ε N x ≤ ε - (if y = P x then 0 else 1) := by
  let f (z) := score ε (N z)
  have one (z) : 1 ≤ f z := score_one (h.slow z) (h.zero z) e
  have pos (z) : 0 < f z := lt_of_lt_of_le zero_lt_one (one z)
  have upper : (2:ℝ)^(-ε) * (∑ z ∈ S x, f z) ≤ f x := by
    have eq : f x = 1 + (2:ℝ)^(-ε) * (∑ z ∈ S x, f z) := recursion h e x
    linarith
  let a : ℝ := if y = P x then 0 else 1
  have step : (2:ℝ)^a * f y ≤ ∑ z ∈ S x, f z := by
    by_cases eq : y = P x
    · simpa [a,eq] using (Finset.single_le_sum (f := f) (fun z _ => (pos z).le) edge)
    · have sub : ({y,P x} : Finset X) ⊆ S x := by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · exact edge
        · exact hit _
      have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun z _ _ => (pos z).le)
      rw [Finset.sum_pair eq] at pair
      have b : f y ≤ f (P x) := best x y edge
      simp only [a,ite_eq_right eq,Real.rpow_one]
      linarith
  have raw := (mul_le_mul_of_nonneg_left step (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (-ε))).trans upper
  rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at raw
  have l := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (pos y)) raw
  rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (pos y).ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at l
  change Real.logb 2 (f y) - Real.logb 2 (f x) ≤ ε - a
  linarith

/-- Equation (5), counting the edges traversed. -/
theorem mistakes (h : PrefixCounts S N) {ε : ℝ} (e : 0 < ε)
    {P : X → X} (hit : ∀ x, P x ∈ S x)
    (best : ∀ x y, y ∈ S x → score ε (N y) ≤ score ε (N (P x)))
    (z : ℕ → X) (n : ℕ) (path : ∀ j, j < n → z (j+1) ∈ S (z j)) :
    (∑ j ∈ Finset.range n, if z (j+1) = P (z j) then (0:ℝ) else 1) ≤
      ε*n + H ε N (z 0) := by
  have t := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => edge_cost h e hit best (path j (Finset.mem_range.mp hj)))
  rw [Finset.sum_range_sub (fun j => H ε N (z j)),Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at t
  have pos : 0 ≤ H ε N (z n) := Real.logb_nonneg (by norm_num)
    (score_one (h.slow _) (h.zero _) e)
  linarith

end SubexponentialRanks
